# Historical Puerto Rico road graph

This offline experiment measures distances in an idealized road network. The September 2017 reports precede the January 2018 road snapshot. Post-event map edits, historic omissions, and the filter for impassable roads may all affect the result. A reported location gives no verified duration, direction, or extent of a closure. Neither an inventory status of `OPEN` nor a mapped road establishes availability during the event. These tables are unsuitable for navigation, emergency response, or clinical decisions.

## Inputs and attribution

Supply the following files in one source directory. The script checks the SHA-256 digest of each input. All six TSVs and their summary stay in the ignored `local/` directory. Keep source data outside the distributed code or in `local/input/`.

* © [OpenStreetMap contributors](https://www.openstreetmap.org/copyright), [Open Database License 1.0](https://opendatacommons.org/licenses/odbl/1-0/). The [Geofabrik download archive](https://download.geofabrik.de/north-america/us/puerto-rico/puerto-rico-180101.osm.pbf) Puerto Rico extract `puerto-rico-180101.osm.pbf` is 66,405,307 bytes. Its replication timestamp is `2018-01-01T21:43:02Z`. SHA-256 is `5f18effa198693148f74c941ceaa22b2fb7718a1691df9e27da405167e549d97`. Retain attribution and review the ODbL terms before sharing a derived database or map.
* [RouteBlocked on HydroShare](https://www.hydroshare.org/resource/76502ab28c5744f98e2bbad5155e39c7/). Use the five `RouteBlocked` files with extensions `.shp`, `.shx`, `.dbf`, `.prj`, and `.cpg`. The optional spatial indexes are unused.
* [Hospitals_PR on HydroShare](https://www.hydroshare.org/resource/56cd16e529e14f7dbf26016374d8df9f/). Use the same five extensions for `Hospitals_PR`. Both source shapefiles use WGS84. The ten files were checked against the resource indexes before pinning their SHA-256 digests. Consult each resource for authorship, citation, and terms.

## Reproduce and check

From this directory, use Python 3.11 or later with the packages in `requirements.txt`. The archived run used Python 3.14. No script downloads inputs or updates a remote system.

```sh
python3 -B -m unittest discover -v
nice -n 19 python3 -B prepare.py local/input
nice -n 19 python3 -B verify.py local/input
```

The synthetic tests include parallel edges, coincident coordinates on different levels, isolated sites, ambiguity and radius checks, and all eight subsets of three failures in both routing directions on a toy graph. The verifier checks all exported geometries, site offsets, candidate distances, and correspondence between candidate IDs and raw segments. It compares shortest distances from the lowest numbered hospital vertex to every retained vertex before and after compression. It does this with no closures and with all distinct 100 m primary matches closed, both ignoring and enforcing the recorded directions. The comparison includes unreachable vertices.

## Construction

1. Read OSM ways of classes `motorway`, `trunk`, `primary`, `secondary`, `tertiary`, their `_link` variants, `unclassified`, `residential`, `living_street`, `service`, and `road`. This excludes tracks, pedestrian paths, construction, and all other classes. Drop areas, impassable or collapsed ways, and ways with listed restrictions in any of `access`, `vehicle`, `motor_vehicle`, or `motorcar`. Also drop driveways, parking aisles, drive-throughs, emergency access and bus-only service subtypes. See `KINDS`, `RESTRICTED`, `NONTHROUGH`, and `exclusion` for exact values. The rule is conservative when access tags disagree. It ignores barriers on nodes, conditional access and turn restrictions.
2. Each consecutive pair of distinct OSM node IDs forms a physical edge indexed by way ID and zero-based segment position. Adjacent ways connect only through shared node IDs. Crossing geometry alone creates no junction. Compute WGS84 geodesic lengths, round each to the nearest centimetre and enforce a minimum of one centimetre. Seventeen raw segments required the minimum. The study treats roads as undirected. Diagnostics use explicit `oneway`, including `-1`, and default to one-way on motorways and roundabouts unless tagged otherwise.
3. Keep reports west of longitude -65.6 with symbol `Route Blocked`. Use the UTC calendar date recorded in `DateTimeS`. This longitude rule is a reproducible main-island proxy. For each point, project nearby segment endpoints to an ellipsoidal azimuthal equidistant plane centred on the point. Measure distance to the straight segment between projected endpoints. Expand the search box until the closest segment and a distinct-way runner-up are comfortably inside it. Break ties by OSM way ID then segment position. The closest segment qualifies at each inclusive threshold of 25, 50, and 100 metres. Report all candidates within 100 metres. Flag ambiguity when a second distinct OSM way is within 100 metres and no more than 5 metres farther than the best match. A single road may comprise several ways. Neither proximity nor a unique nearest way proves the affected segment.
4. Select `GENERAL ACUTE CARE` hospitals west of the same longitude, with status `OPEN` and validation method other than `UNVERIFIED`. Snap each site to the nearest eligible raw road node using WGS84 geodesic distance with OSM ID as the tie-breaker. The site offset is recorded separately and excluded from graph distances. No site is moved to force connectivity.
5. Preserve each snapped hospital node and both endpoints of every 100 m candidate, including nonprimary alternatives. Recursively prune ordinary leaves. Replace each maximal chain of unprotected degree-two vertices by its summed integer length, retaining each parallel chain separately. Record whether travel is possible along the entire chain in either direction. Drop positive loops and components with no preserved endpoint. Every candidate failure remains a single original segment. Any shortest path between retained vertices can omit unprotected dead ends and loops. A path entering an unprotected chain either traverses it fully or backtracks, so expansion and contraction preserve shortest distances for every subset of candidate failures. This guarantee covers offline distances with candidate failures only. Removing vertices can change the online policy’s choices and tie breaks. Every policy in the study uses the same frozen compressed graph.
6. Label retained components by descending vertex count, breaking ties by minimum OSM ID. Keep disconnected components with protected vertices. A pair disconnected after a closure has infinite distance. The experiment must count it separately from finite ratios.

## Tables

All tables use UTF-8, tabs, a single header, and zero-based IDs. Use a tab parser because city names may contain spaces. Offsets use metres and coordinates use longitude then latitude in decimal degrees.

| File | Meaning |
| --- | --- |
| `nodes.tsv` | Dense `id`, original `osm`, `lon`, `lat`, and `component`. Increasing OSM ID. |
| `edges.tsv` | Data-row number is the immutable edge ID. Columns start with `u v cm forward reverse`. Flags describe whole-chain traversal from u to v and back. `segments`, `first_way`, and `first_part` identify chain length in segments and the first segment's source. Sorted by endpoint IDs then raw first edge. |
| `polylines.tsv` | `edge` followed by a space-separated sequence of `lon,lat` pairs from u to v, including internal nodes. |
| `reports.tsv` | `id date lon lat edge meters` followed by three threshold IDs, segment and distinct-way counts, ambiguity, runner-up distance and gap, nearest way and part, `source_row` and UTC `stamp`. Sorted by timestamp then source row. `edge` equals `edge100`. Missing assignments use -1, with the nearest distance retained. |
| `alternatives.tsv` | `report rank edge meters way part` for every candidate within 100 m, including primary rank 0. Multiple reports may match the same edge. Deduplicate edge IDs within each failure set. |
| `hospitals.tsv` | `id city lon lat node meters source_row component` in source order. Distinct sites may share a vertex. |
| `summary.json` | Input counts, snap and compression diagnostics, and SHA-256 digests of the TSVs. |

## Reproduction checks

The raw filter retained 132,043 ways, 984,579 nodes and 1,019,101 segments. The export has 62,064 vertices and 95,257 edges. Of those edges, 14,786 permit only one direction and three permit neither full direction under the tag diagnostic. Component 0 has 62,060 vertices and all primary matches. Three nonprimary alternatives belong to a four-vertex component. The 62 sites map to 61 distinct vertices, with median offset 47.85 m and maximum 181.91 m.

| Radius | Matched reports of 88 | Distinct primary edges | Reports with multiple ways in radius |
| --- | ---: | ---: | ---: |
| 25 m | 76 | 75 | 35 |
| 50 m | 80 | 79 | 53 |
| 100 m | 83 | 82 | 65 |

All five unmatched reports at 100 m are dated September 25. Nine reports meet the 5 m ambiguity rule. Reports 21 and 44 from different UTC dates share edge 78641. The 1,352 candidate rows cover 1,107 distinct segments. The median nearest report offset is 3.23 m. Rebuilding produced identical bytes for all six TSVs. From hospital vertex 1306, the undirected graph reaches 62,060 vertices with all edges open and 61,957 with all 82 primary edges closed. The direction diagnostic gives 62,031 and 61,868 respectively.
