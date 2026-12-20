# Reading the Puerto Rico study

Open [Puerto Rico road study.html](../Puerto%20Rico%20road%20study.html) in a current browser. It works from disk and makes no automatic requests. Only the source links require a connection. Select **Español** to switch the entire study to Spanish.

This historical model uses January 2018 roads. It cannot establish access, current hospital status, travel time or how to respond in an emergency. The simulated closures in this study are hypothetical. The [multiple-closure study](../experiments/PROTOCOL.md) is a separate experiment.

## Reading the original map

1. Change the span of a report. The five counts are independently minimized for their respective rules. A report asks whether consecutive segments on one chain are all open. Even the 250 m rule allows a longer single segment. Circles can overlap. Choose a numbered report to inspect it and open a trip that needs it.
2. Pick **One trip**. Direction matters. The two paths show where a model traveller would go on clear roads. One is a shortest route. The other is a shortest route that keeps the distance guarantee given a specific minimum list. The gold markers are the answers needed on the displayed guaranteed path. The expandable list identifies them even at a dense junction.
3. Try **Test one closure**. The marker selects a feasible unreported blockage on the chosen path with maximum travelled-to-informed distance ratio. The map retains the two clear routes. The detail gives the distance to discovery, the backtrack to the chain entrance and the informed recovery from that entrance. Off-route closures cannot raise the clear-case ratio. A closure disclosed before travel permits an informed shortest route. The worst ratio over all feasible worlds therefore equals the larger of the clear ratio and the displayed test ratio when one exists.

The benchmark has 61 snapped hospital-site nodes. A single deletion can disconnect the requested pair in 3,238 of the 3,660 directed trips. The interface shows the number of such segments per selected trip. There is no guarantee when the trip is impossible. A minus one in the no-check CSV column means that no policy meets the guarantee using local observations alone. All pairs are connected on clear roads.

## Comparing plans

Choose **Compare plans** to explore three questions at the 250 m rule. All use the same trip panel. Only one request needs to occur. A shared answer is available to any request. A trip-specific question can be chosen after learning the origin and destination. Both kinds are answered before travel. Each answer is assumed immediate and accurate.

1. **Share checks.** With no trip-specific allowance the minimum common list has 188 entries. With up to 10 more per trip it has 29. Drag the slider through all 26 levels or open the table. Select either of two fixed orders to see which common entries remain when every shorter list must use the beginning of the same order. The orders minimize the largest extra count or percentage across levels. The bar chart and map use the selected strategy. The three figures below the chart compare all strategies. Distinct intervals may overlap. This view minimizes counts. It makes no claim of shortest clear paths.
2. **Add checks.** Start with the original 188 questions. At each round, choose the best single addition or the best pair for total clear-road travel. At 25 additions the pair method saves more distance overall, yet fewer trips benefit. Compare matched purchase counts with the slider. Triangles mark earlier additions, diamonds the most recent and circles the original set. The trip table gives changes relative to the original 188. The sentence above it compares the two new policies directly. No global optimum is claimed for the complete sequences.
3. **Set priorities.** With the original 188 shared answers, allow up to 20 more per trip and cap the sum of those allowances. Each trip has equal weight. Try 639 for a case where a larger allowance reduces the worst ratio while increasing the total distance under that priority. The chart plots the mean difference between the two objectives at each sum. The number box and arrow keys reach every integer sum. The example at 18,300 includes individual allocations and a third policy. It preserves the lowest maximum ratio, then minimizes the largest increase relative to one recorded shortest-total allocation, then breaks ties by total distance.

The **View original route** button opens that trip in the original 188-check plan. The comparison maps identify common checks only. No alternative route geometry is implied. Distances and ratios in the comparisons describe clear roads. Every plan retains the twofold distance guarantee in each feasible single-closure scenario.

Use the footer to export numeric CSV tables for the current view. The detailed priority file uses the sum of 18,300. Its `total_checks`, `ratio_checks` and `limited_checks` columns count only the questions reserved for that request, under the three objectives respectively. Distances are integer centimetres. In the full budget file the ratio numerator and denominator describe the lowest achievable maximum clear distance ratio. An allowance need not be exhausted.

The [planning study](../experiments/staged/README.md) documents the archives, replay and mathematical proofs. The 3,660 directed trips and 61,920 aggregate choices, including the zero allowance, are different units of analysis.

## Rebuild and check

Use the [road preparation guide](../experiments/roads/README.md) and [shared study](../experiments/shared/README.md) for the pinned inputs. Work from the project root. The map builder requires the Python packages in `experiments/roads/requirements.txt` plus Shapely 2.1.2. The recorded run used Python 3.14. A clean replay creates the replacement index. If the checked index is already available, pass its path directly.

```sh
set -e
work=$(mktemp -d)
nice -n 19 python3 -B -m experiments.shared.report --out "$work"
nice -n 19 python3 -B -m atlas.generate --index "$work/cache/index.txt" --out "$work/atlas.json"
nice -n 19 python3 -B -m atlas.verify "$work/atlas.json"
python3 -B -m atlas.publish "$work/atlas.json" "$work/Study.html"
ATLAS_HTML="$work/Study.html" python3 -B -m unittest tests.test_atlas tests.test_atlas_expand tests.test_atlas_archives
```

The shipped copy embeds the unchanged Lato regular and black fonts under [SIL OFL 1.1](LATO.txt). To include those fonts, add `--fonts /usr/share/fonts/truetype/lato` or the path of the same two originals. For the offline browser checks use Python Playwright with its matching Chromium installation.

```sh
python3 -B atlas/browser.py "$work/Study.html" --out "$work/screens"
```

The payload digest and semantic verifier protect this frozen release. Regenerating with a different geometry library or source snapshot can change the payload. Review any difference before accepting a new digest. The viewer uses the 94,259-chain index built from original road positions. The 95,257-edge table made with protected historical report nodes has a different numbering. The geographic join checks raw positions, directions, endpoint identities and lengths. The coastline and contextual streets are simplified for display. Costs use integer centimetres on the original graph. Distances, report counts and disconnections are computed from the archived certificates and full replacement index.

See the [mathematical study](../paper/shared.tex) for the pricing proof, [report list](../experiments/results/shared/reports.csv), [ordered pairs](../experiments/results/shared/trips.csv) and [separate verifier](../experiments/shared_audit/README.md). Roads and coast © [OpenStreetMap contributors](https://www.openstreetmap.org/copyright), [ODbL 1.0](https://opendatacommons.org/licenses/odbl/1-0/) via [Geofabrik](https://download.geofabrik.de/north-america/us/puerto-rico/puerto-rico-180101.osm.pbf). Site labels and source locations come from [HydroShare Hospitals_PR](https://www.hydroshare.org/resource/56cd16e529e14f7dbf26016374d8df9f/). OpenAI Codex (GPT-6) developed the proofs, programs and viewer. Independent human review is unconfirmed. See the [data and license notice](../DATA.md).
