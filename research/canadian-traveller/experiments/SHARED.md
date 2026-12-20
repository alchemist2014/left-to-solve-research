# Shared road reports across a panel of trips

This exploratory study extends DEADLINES.md and INTERVALS.md. All earlier single-trip outcomes are known. The question here is whether one list of checks acquired before travel can cover every possible trip in the panel. Static closures, a surviving route and truthful immediate answers are assumptions. We are testing a mathematical model. Nothing in the experiment establishes real road or hospital access.

## Scope

Use the original map, its simplified directions and integer lengths, all 61 distinct hospital-site vertices, and every one of the 3,660 ordered trips between distinct vertices. Use only map geometry and the terminal list. Hurricane blockage positions and dates play no role in this study. The map has 1,019,101 original segment statuses. As in INTERVALS.md, the reduction to chains keeps sites as boundaries and preserves the individual segment observations and reversals.

The purchaser chooses the same reports for every trip before it is known which trip will be required. Treat each trip separately once the answers are obtained. Each traveller receives only the shared answers, the map and its own free incident observations. No other traveller needs to move. For each request assess the clear case and every single deletion that leaves that trip possible from its own source. No joint promise excludes a failure simply because it would disconnect some *other* pair. The purchaser cannot rely on incidental information from other sites. Trips are unweighted. The rule permits zero or one closed segment, fixed in advance, and requires each physical walk to cost at most twice that world's shortest surviving distance.

The primary information unit is the correct status of a single original segment. Also consider a report saying whether every segment of an interval of one chain is open. Use the 250 m range from INTERVALS.md as the main grouped comparison. A singleton remains allowed regardless of length. The same physical report serves both traversal directions. If the answer identifies a blockage somewhere on a chain, any through route on that chain is impossible. A shortest route omitting the chain suffices for every feasible position of the closure in the report.

## Questions and comparisons

Minimize the number of distinct reports needed for a universal guarantee. A feasible plan consists of a common list of reports and one clear route witness per trip. Report the lower and upper bounds separately until they coincide by exact checks. For the same fixed report list minimize each trip's clear length and report means of individual distance ratios, mean extra kilometres, nearest-rank 95th percentiles, the maximum and the number of trips on a clear shortest path. Equal-size lists can give different distances. A minimum-size certificate alone makes no claim to minimize clear length over tied lists.

Compare with no reports, with separately minimized trip costs, and with the union of checks for the previous minimum-check paths. Separate the effect of simple deduplication from any gain through changing paths. The sum over separately purchased reports is a comparison scenario. It is neither a required number in a shared system nor a count of staff actions. For grouped reports measure both the union of identical intervals and the least number of intervals covering the union of required positions on those same paths. If feasible, also check the sensitivity to 100 m, 500 m, and full-chain reports.

## Verification

Use the one-failure path criterion. On the all-clear execution, every late segment of the first-visit path of any feasible policy must be covered by the common reports. Conversely a covered path can be used with shortest recovery after disclosure. Check distances and all required observations under original segment permissions, including direction changes within each chain. Verify lower certificates independently of any numerical optimizer used to find them. On small networks compare with an exhaustive search over reports, routes and single failures. Bind results to the actual map, protocol and input hashes. Keep the full travel guarantee distinct from the number of trips feasible on clear roads alone.

No live status lookup, demand model, dispatch commitment or emergency guidance is involved.
