# Reducing the number of status requests

This follow-up to GUARANTEES.md was specified after a pilot of 49 scoring or search-limit combinations per map, before trying the new rules elsewhere. It studies the cost of information under the model. These simulations cannot establish which roads actually opened, safe travel, response times or health effects.

## Splitting the destinations

Keep the 61 distinct nodes and 11 assignments in both views. Sort hospital tuples of longitude, latitude, city and compressed node, then keep the first occurrence of each node. Zero-based ranks 3, 9, ..., 57 give the pilot targets 26624, 24009, 30103, 1306, 59869, 51048, 51490, 51506, 50955 and 20949. The other 51 are evaluation targets. All other sites serve as origins. Use the same groups on both maps. Each scenario has 600 pilot and 3,060 evaluation trips. Only the pooled 50 m scenario entered the pilot. Earlier studies used these maps and pairs with different rules. The 51 destinations were held out of this pricing selection only. Origins overlap and routes share roads.

## Fixed comparisons

Use mode 4's marks, fallback, free local observations and accurate status checks of individual physical links from GUARANTEES.md. Allow 65,536 nonstale vertex extractions per witness search, counting the start. Only the route planning tree uses the scores below. Reversible steps always have score w, their length in centimetres. The same link must permit the reverse direction to qualify.

| Rule | One-way step score |
|---|---|
| plain | w |
| previous | w plus 100,000 if the head differs from the immediate postdominator of the tail |
| flat100 | w plus 10,000 |
| flat500 | w plus 50,000 |
| scale3 | 3w |
| scale8 | 8w |
| scale16 | 16w |

A multiple of length adds consistently along subdivided one-way stretches. Flat fees depend on segmentation. The number of checks and observed statuses may change in both cases. Search for a certificate by number of unknown links followed by physical length. The arrival proof still applies. Planning scores are positive and fixed between new failures. Every move needs the same proof of continuation. No policy receives hidden information or a count bound. Only actual length enters the distance score.

## Main comparison and diagnostics

Compare scale3 with full-route verification and plain on the 3,060 evaluation trips in the original pooled 50 m assignment. Report all rules, both groups, overall figures, both maps and all scenarios. Compare to the archived whole, safe, cautious and local arms at the old cap of 128. Measure means, nearest-rank p95 and maxima of checks and individual distance ratios, zero checks, trips needing more checks than the full route, query visits and detected closures. Include the longest detours. Reject any stranding by a guaranteed rule. Use paired comparisons to isolate the effect of search size.

Compare all new trips on the compressed map between Python and C++ by complete movement and query digests, counts, endpoints and costs. Run C++ on original links. Separately audit each returned trace and compare against independently verified informed optima and the pilot. Reuse across scenarios only for the same map, origin, destination and rule, when every encountered incident status and remote answer is identical. Keep the original records unchanged and hash the new study.
