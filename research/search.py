"""Repeat the public arXiv and Zenodo queries. Network access required.

Only bibliographic fields and error statuses are saved. Results depend on date,
index coverage and the public endpoints' rate limits. No proof uses this script.
"""
import argparse
import datetime as dt
import html
import json
from pathlib import Path
import time
import urllib.parse
import urllib.request
import re

QUERIES = [
    'Gatzweiler AND Krattenthaler AND "Conjecture 3"',
    '"fake Gaussian" AND positivity',
    '"five consecutive complementary weights"',
    '"five central exponents"',
    '"complementary weight systems" AND positivity',
    '"arbitrary multiplicities" AND "Gatzweiler"',
    '"2502.06032"',
    '"shifted cyclotomic"',
    'Gatzweiler AND positivity',
    '"q-binomial" AND positivity',
    '"symmetric exponents" AND "cyclotomic"',
    '"regular weight systems" AND "positivity"',
]
ARXIV = [
    "Gatzweiler", '"fake Gaussian sequences"', '"shifted cyclotomic"',
    '"q-binomial" AND "positivity" AND "quotient"', '"complementary weight systems"',
    '"five consecutive complementary weights"', '"five central exponents"',
    'Gatzweiler AND "arbitrary multiplicities"', '"fake Gaussian" AND symmetric',
    '"weight systems" AND quasihomogeneous AND "gcd"',
    '"weighted complete intersections" AND "positivity"',
    '"Hertling" AND "regular weight systems"',
]


def fetch(url):
    request = urllib.request.Request(url, headers={"User-Agent": "SymmetricFive-bibliography/1.0"})
    with urllib.request.urlopen(request, timeout=30) as r:
        return r.read()


def search(source, q):
    if source == "Zenodo":
        url = "https://zenodo.org/api/records?" + urllib.parse.urlencode({"q": q, "size": 25})
    else:
        params = {"query": q, "searchtype": "all", "abstracts": "show",
                  "order": "-announced_date_first", "size": 50}
        url = "https://arxiv.org/search/?" + urllib.parse.urlencode(params)
    entry = {"source": source, "query": q, "url": url,
             "time_utc": dt.datetime.now(dt.timezone.utc).isoformat()}
    try:
        result = fetch(url)
        if source == "Zenodo":
            hits = json.loads(result)["hits"]
            entry["total"] = hits["total"]
            entry["records"] = [[str(a["id"]), a["metadata"]["title"]] for a in hits["hits"]]
        else:
            text = result.decode("utf-8")
            titles = [" ".join(html.unescape(re.sub("<[^>]*>", "", s)).split())
                      for s in re.findall(r'<p class="title is-5 mathjax">(.*?)</p>', text, re.S)]
            ids = re.findall(r'href="https://arxiv.org/abs/([^"]+)"', text)
            if len(titles) != len(ids) or (not ids and not re.search("no results|did not match|no papers|could not find|no matches", text, re.I)):
                raise ValueError("Review the arXiv search layout by hand")
            entry["records"] = list(zip(ids, titles))
    except Exception as exc:
        entry["error"] = str(exc)
    return entry


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=Path("catalog-recheck.json"))
    parser.add_argument("--arxiv-only", action="store_true")
    args = parser.parse_args()
    log = []
    for source, terms, pause in (("Zenodo", QUERIES, 2), ("arXiv", ARXIV, 5)):
        if args.arxiv_only and source != "arXiv":
            continue
        for query in terms:
            entry = search(source, query)
            log.append(entry)
            print(source, query, entry.get("error", len(entry.get("records", []))), flush=True)
            args.output.write_text(json.dumps(log, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
            if "429" in entry.get("error", ""):
                break
            time.sleep(pause)


if __name__ == "__main__":
    main()
