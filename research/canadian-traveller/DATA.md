# Road data, licenses and offline replay

This historical model uses [OpenStreetMap](https://www.openstreetmap.org/copyright) roads and coastline, © OpenStreetMap contributors, from the [Geofabrik Puerto Rico archive](https://download.geofabrik.de/north-america/us/puerto-rico/index.html). The [January 1, 2018 extract](https://download.geofabrik.de/north-america/us/puerto-rico/puerto-rico-180101.osm.pbf) postdates the September 2017 reports. The models do not establish present or historical access, facility availability, response time or safe routing.

The OpenStreetMap-derived databases in this release, including the filtered and contracted road graphs, matching information and geographic data embedded in the atlas, are available under the [Open Database License 1.0](https://opendatacommons.org/licenses/odbl/1-0/). The release provides the machine-readable road tables and the methods and additional data needed to reproduce changes free of charge. See [road preparation](experiments/roads/README.md), [original segment export](experiments/raw.py), [chain contraction](experiments/deadline_roads.py), [shared calculations](experiments/shared/README.md) and [geographic processing](atlas/shore.py). The complete atlas payload is JSON in the HTML element with ID `dataset`.

* The Federal Emergency Management Agency's [Blocked roads in Puerto Rico and US Virgin Islands after Hurricane Maria](https://www.hydroshare.org/resource/76502ab28c5744f98e2bbad5155e39c7/) is available through HydroShare under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The experiment filters the reports by location and symbol, groups them by UTC date, matches them to candidate road segments and constructs simulated closure sets. These modifications and scenarios are the study's own. Original event data retain their source terms.
* The U.S. Department of Homeland Security's [Hospitals of Puerto Rico](https://www.hydroshare.org/resource/56cd16e529e14f7dbf26016374d8df9f/) comes from HIFLD via HydroShare, which lists its terms as “None (Public Use).” The study filters the inventory and maps 62 sites to 61 distinct road vertices. The resulting 3,660 ordered trips are weighted equally.
* The two original Lato fonts embedded in the atlas retain their [SIL Open Font License 1.1 and copyright notices](atlas/LATO.txt).

The simulated single-closure experiments and the atlas use 94,259 chains with 572,680 retained physical positions. The multiple-closure comparison uses a separate graph with 95,257 links that preserve extra report endpoints. Their chain identifiers differ. The original graph has 1,019,101 physical segments.

### Working from archived files

Keep files byte-for-byte, including line endings and compressed archives. Use a fresh checkout for rebuilding inputs or rerunning generators, which can replace archived files. The [shared replay](experiments/shared/README.md) regenerates the replacement index in a temporary directory. Continue from that directory with the same shell variable `work` to check predeparture classification.

```sh
nice -n 19 python3 -B -m experiments.access.report \
    --cache "$work/cache" --map "$work/map.txt" --out "$work/access"
diff -r experiments/results/access "$work/access"
```

The [staged study](experiments/staged/README.md) distinguishes quick checks against saved tables from the more expensive map replay. The [pilot](experiments/pilot/README.md) includes 58,800 exploratory records. The follow-up replay covers 8,400 selected outcomes. The other pilot records are descriptive.

### Rebuilding from upstream sources

See the [road guide](experiments/roads/README.md) for the 11 pinned inputs and preparation steps. From the project root, regenerate the original graph and site mapping with

```sh
nice -n 19 python3 -B -m experiments.raw experiments/roads/local/input/puerto-rico-180101.osm.pbf
```

The compressed direction file `experiments/local/mixed.txt` starts with the vertex and edge counts `62064 95257`. Each subsequent line contains the first five columns of `edges.tsv` in order, omitting its header. Fields use single ASCII spaces, with an LF at the end of each line.

Road preparation uses [pinned packages](experiments/roads/requirements.txt). The three original-graph oracle receipts record a separate environment with NumPy 2.5.5 and SciPy 1.18.1. The [atlas guide](atlas/README.md) gives the additional geometry and browser dependencies. The numerical discovery step uses SciPy. Replay of the shared certificates requires Python 3.11 or later and a C++17 compiler. Some other checks require Boost.Multiprecision headers and OpenSSL development headers with libcrypto.
