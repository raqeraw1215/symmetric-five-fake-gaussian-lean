# GitHub search record

Searches ran on 26 December 2026 UTC. The file, commit, repository and issue indexes were queried separately. The numbers are the lengths of bounded result lists, including irrelevant matches. A dash means that no usable result was returned. A zero means the call succeeded and returned an empty list. No global index is complete.

## Main phrase searches

| Query | Files | Commits |
|---|---:|---:|
| `Gatzweiler Krattenthaler "Conjecture 3"` | 12 | 0 |
| `"symmetric" "fake Gaussian" positivity` | 7 | 1 |
| `"five consecutive complementary weights"` | 0 | 0 |
| `"five central exponents" Gaussian` | 0 | 0 |
| `"complementary weight systems" positivity` | 1 | 1 |
| `"arbitrary multiplicities" Gatzweiler` | 1 | 0 |
| `"2502.06032"` | — | 12 |
| `"shifted cyclotomic" positivity` | 30 | 3 |
| `Gatzweiler` | 30 | 35 |
| `"five-weight" complementary positivity` | — | 4 |
| `"six-weight" complementary positivity` | — | 1 |
| `"complementary_five"` | 30 | 21 |
| `"symmetric_five" Gaussian` | 16 | 2 |

The first pass requested at most 30 results. Retries requested at most 35 for general code and commits. Some calls reached a secondary rate limit, an HTTP 408 timeout or a service error. In particular the bare arXiv identifier timed out in file search. Including the author name returned relevant files. Exact file searches for known phrases inside the target repository missed real files. We therefore used the directory API and pinned file URLs independently of search.

## Follow-up queries

| Index | Query or scope | Returned |
|---|---|---:|
| repositories | `Gatzweiler` | 3 |
| repositories | `fake Gaussian positivity` | 1 |
| repositories | `shifted cyclotomic` | 4 |
| code | `"shifted-cyclotomic-positivity"` | 0 |
| code | `"complementary" "five-weight" "gcd"` | 14 |
| commits | `"shifted cyclotomic"` | 26 |
| commits | `"fake Gaussian" "symmetric"` | 1 |
| code | `"Gatzweiler" "symmetric"` | 12 |
| code | `"Gatzweiler" "fake Gaussian"` | 10 |
| code | `"Gatzweiler" "five" "conjecture"` | 12 |
| code | `"gly_positivity"` | 1 |
| code | `"shifted cyclotomic positivity"` | 0 |
| code | `"five consecutive" "complementary" "Gatzweiler"` | 1 |
| issues | `"Gatzweiler" "symmetric"` | 4 |
| issues | `"fake Gaussian" "positivity"` | 6 |
| issues | `"2502.06032"` | 7 |
| commits | `"five-weight"` in FlareZ123/sniper | 13 |
| commits | `"six-weight"` in FlareZ123/sniper | 6 |
| issues | `"complementary" "six-weight"` in FlareZ123/sniper | 13 |
| issues | `"shifted cyclotomic" "positivity"` | 11 |
| commits | `"complementary" "positivity"` | 25 |
| code | `"2502.06032" Gatzweiler` | 25 |
| code | `"six-weight" "positivity"` in FlareZ123/sniper | 0 |
| code | `"five-weight" "positivity"` in FlareZ123/sniper | 0 |
| commits | `"consecutive complementary weights"` | 0 |
| code | `"Gatzweiler" "Conjecture 3"` in five public math repositories | 0 |
| issues | `"Gatzweiler" "Conjecture 3" updated:>=2026-12-11` | 25 |

The follow-up lists are capped at 12, 25 or 35 items. The five-repository file query included Open Math Agents, google-deepmind/formal-conjectures, openai/math, the-omega-institute/trureturing and AccelerateHumanity/open-math-swarm. An updated-issues filter also returned unrelated material.

## Direct inspection

- The [published four-position project](https://github.com/raqeraw1215/symmetric-four-fake-gaussian-lean/commit/2cdf98e4254dc6ce92bdb473e4a8b51f6c8b8b09) was checked against its local checkout. See the [file-by-file analysis](FOUR_TO_FIVE.md).
- For [FlareZ123/sniper](https://github.com/FlareZ123/sniper/tree/45f5eec7cb99ce77184f13448005e822bca3db9c/problems/shifted-cyclotomic-positivity), we checked the latest visible head, the 20 requested problem-path commits, the directory listing, the [75 note files](NOTES.md) and [issue 2802](https://github.com/FlareZ123/sniper/issues/2802) with 58 comments. The [last comment](https://github.com/FlareZ123/sniper/issues/2802#issuecomment-7432729212) distinguishes the five-label result from the general symmetric conjecture.
- Selected commits include the [five-factor proof](https://github.com/FlareZ123/sniper/commit/16b14ca1975730e1519b289cbf7861978ef28fca), [full-chain review](https://github.com/FlareZ123/sniper/commit/5fbd27ca7aabaed6f3c687895eea899fc6cc96fa), [two-unit six-factor result](https://github.com/FlareZ123/sniper/commit/0a179f527237452f9b01adead87a3bc3f903b909) and [six-factor direct matches](https://github.com/FlareZ123/sniper/commit/c0a5bfb6fa7cadab9956d8fe6777fcd78e77a88c). A [separate six-weight certificate](https://github.com/FlareZ123/sniper/commit/661d94a0b31fa9813cf865e7fabef6c3671cf946) concerns weighted Bernoulli tails and graph counts, outside this problem.
- The [Open Math Agents statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/arxiv-2502.06032.lean) and [later proof compression](https://github.com/lefttosolve2/open-math-agents/pull/306755) concern Conjecture 1. The [Google DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/9997) gives the ordinary Gaussian quotient as well. The [AccelerateHumanity batch](https://github.com/AccelerateHumanity/open-math-swarm/blob/5bb9568e551454ff52408d2e42f31933175289ec/cloud/batches/h049.json) contains an abstract of arXiv 2611.38489.
- Compare the [Omega Institute's bounded search](https://github.com/the-omega-institute/trureturing/issues/8323), [Aurantium's fixed length and all-shifts condition](https://github.com/Aurantium-47/stanton-eleven-entry-w-positivity), [CoPEER's formal counterexample](https://github.com/qqliu/CoPEER/blob/main/mathematics/extensions/07_fake_gaussian/FakeGaussian.lean), [the scope correction in issue 78](https://github.com/1337isnot1337/solved-conjectures/issues/78) and [the four-factor Conjecture 4 family](https://github.com/aliromman/math/tree/main/conjectures/GatzweilerKrattenthalerShift). The [Wave 44.3 result](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/0935a94b09d2933f408bdc0b854e8acc02c5f527/results/enumerative-combinatorics/wave-44-3-gaussian-quotient-counterexamples/PROOF.md) addresses a normalized quotient from a different MathOverflow problem.

Queries and direct inspection only address public records available through the services on the stated date. They do not establish priority.
