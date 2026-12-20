# Recognizing disconnection before a journey

This is an exploratory extension of the shared report study. We know its results and the single-deletion vulnerability counts. We wrote the following design before measuring the additional observation costs. The setting is a static mathematical example. It gives no assurance about real roads, hospital access, traffic, communications or safety.

## Fixed questions

Use the original map in [the shared study](SHARED.md), retaining all 1,019,101 physical segment statuses and all 3,660 ordered trips among 61 distinct site vertices. Use the same chain boundaries, both directions of a physical road together and integer lengths. The 250 m reporting rule is primary here. Also run individual segments, 100 m, 500 m and uncapped single-chain intervals. Any single segment is legal, including one longer than the nominal range. A report asks if all positions in its interval are open. Answers are immediate, truthful and free of transmission error. Neither historical blockage coordinates nor a distribution of failures are used.

A central observer has to classify every pair as reachable or unreachable before anyone moves, given the public promise of at most one or at most two closures. Do not assume connectivity after the closures. Measure the exact minimum number of reports in a single fixed list. Separately study the minimum worst-case number when the next question may depend on previous answers. Neither observer has free endpoint information. The task is an exact yes or no for every pair in every allowed world. A yes alone gives no guarantee that a traveller with that information can navigate to the destination.

For a fixed list, also consider a traveller who learns all statuses incident to their origin for free before answering about their own trip. The same reports must suffice for any requested pair. For the one-closure setting, combine classification with the earlier guarantee of travel at most twice the informed distance in each feasible case. Consider both the central observer and origin information for classification. Travel always allows free observations at each vertex, including the source. Where informative, compare the previous purchases for feasible trips with the corresponding augmented plans. Keep lower and upper counts separate whenever optimality remains unproved.

## Measurement

Tabulate single failures that disconnect each pair. Separately tabulate all minimal pairs of failures that do so despite neither closure alone disconnecting that pair. Include raw physical positions as well as chain counts, with no probabilistic interpretation. Report how many pairs can withstand any one failure, and how many can withstand any two.

Use independently checkable witnesses for fixed and adaptive costs. Check the loss calculation by a second method and compare against exhaustive small networks with mixed directions and parallel links. Verify the adaptive cost argument against full decision trees on tiny instances, including repeated opportunities for intervals to overlap. Keep the historical map and prior results unchanged. Document any extension after inspecting these results separately.

Sources are the [frozen road and site data](roads/README.md). Roads © [OpenStreetMap contributors](https://www.openstreetmap.org/copyright), [ODbL 1.0](https://opendatacommons.org/licenses/odbl/1-0/) via [Geofabrik](https://download.geofabrik.de/north-america/us/puerto-rico/puerto-rico-180101.osm.pbf). Facilities come from [Hospitals_PR](https://www.hydroshare.org/resource/56cd16e529e14f7dbf26016374d8df9f/).
