"""File-protocol acceptance checks using a fresh offline Chromium context."""
import argparse
from pathlib import Path
from playwright.sync_api import sync_playwright, expect


def check(page, url, out, mobile):
    problems = []
    page.on("pageerror", lambda e: problems.append(str(e)))
    page.on("console", lambda r: problems.append(r.text) if r.type == "error" else None)
    page.on("request", lambda r: problems.append(r.url) if r.url != url and
            not r.url.startswith(("data:", "blob:")) else None)
    page.set_default_timeout(4000)
    page.goto(url, wait_until="load")
    element = lambda x: page.locator("#"+x)
    press = lambda x: element(x).click()
    select = lambda which, v: element(which).select_option(str(v))

    def shot(name):
        assert page.evaluate("document.documentElement.scrollWidth <= innerWidth+1"), name
        assert not problems, problems
        if out:
            page.screenshot(path=out/(name+("-phone" if mobile else "")+".png"),
                            full_page=True, animations="disabled")

    def metric(key, value):
        expect(element(key)).to_contain_text(str(value))

    expect(element("atlas")).to_be_visible()
    page.evaluate("document.fonts.ready")
    metric("summary", "188")
    metric("summary", "3,660")
    metric("mean", "13.29")
    metric("takeaway", "3,238")
    metric("notice", "travel")
    shot("overview")
    canvas = element("map")
    shapes = set()
    for cap, count, mean in [("individual",533,"13.52"),("100m",304,"13.22"),
                             ("500m",156,"13.39"),("full",133,"13.60"),("250m",188,"13.29")]:
        press("size-"+cap)
        metric("summary", count)
        metric("mean", mean)
        shapes.add(canvas.screenshot())
        assert element("report").locator("option").count() == count+1
    assert len(shapes) == 5
    select("report", 0)
    expect(element("inspect")).to_be_visible()
    metric("inspection", "12")
    shot("interval")
    press("example")
    expect(element("journey")).to_be_visible()
    expect(element("origin")).not_to_have_value(element("destination").input_value())
    press("network")
    press("trip")
    # Start from distinct endpoints and pick by stable site keys.
    select("destination", 12983 if element("origin").input_value() != "12983" else 25728)
    select("origin", 1306)
    select("destination", 25728)
    metric("premise", "whenever a route remains")
    metric("fragility", "5")
    metric("tripDirect", "120.27")
    metric("tripClear", "133.28")
    metric("tripNeeded", "5")
    metric("alone", "1")
    metric("without", "No guarantee")
    press("stress")
    metric("case", "145.51")
    shot("discovery")
    press("language")
    expect(page.locator("html")).to_have_attribute("lang","es")
    metric("premise", "si queda una ruta abierta")
    metric("without", "Sin garantía")
    metric("notice", "viajar")
    metric("summary", "Mayagüez")
    expect(element("origin")).to_have_value("1306")
    press("method")
    expect(element("guide")).to_be_visible()
    metric("guide", "OpenStreetMap")
    metric("guide", "HydroShare")
    metric("guide", "ODbL")
    page.keyboard.press("Escape")
    press("language")
    select("destination", 3594)
    metric("tripClear", "97.99")
    press("swap")
    metric("tripClear", "93.15")
    metric("tripDirect", "84.34")
    press("size-500m")
    metric("tripClear", "87.54")
    press("size-250m")
    press("swap")
    select("destination", 12983)
    metric("tripClear", "21.20")
    metric("tripNeeded", "0")
    select("origin", 45517)
    select("destination", 50955)
    metric("tripNeeded", "37")
    press("checkDetails")
    assert element("checkList").locator("li").count() == 37
    press("checkDetails")
    metric("tripClear", "170.81")
    press("zoomIn")
    press("reset")
    shot("trip")
    select("origin", 51048)
    select("destination", 24009)
    metric("summary", "Castañer")
    metric("summary", "Monacillo Urbano / San Juan")
    # Check the native option state. Playwright's general enabled test
    # retargets some option elements to their enabled select.
    unavailable = element("destination").locator('option[value="51048"]')
    assert unavailable.evaluate("e => e.disabled && e.matches(':disabled')")
    select("origin", 26343)
    select("destination", 26624)
    metric("tripExtra", "3.80 m")
    for s,t in [(59023,59625),(60986,61363),(60986,51851)]:
        select("origin", s)
        select("destination", t)
        press("stress")
        page.evaluate("new Promise(ok => requestAnimationFrame(()=>requestAnimationFrame(ok)))")
        assert page.evaluate("map.fitted"), (s,t)
        if s == 59023:
            shot("proof")
    press("network")
    with page.expect_download() as download:
        press("saveCSV")
    lines = download.value.path().read_text().splitlines()
    assert len(lines) == 3661 and "1306,25728,12027155,13328352" in "\n".join(lines)
    press("language")
    shot("overview-es")
    element("size-250m").focus()
    page.keyboard.press("ArrowRight")
    metric("summary", "156")
    expect(element("size-500m")).to_be_focused()
    shot("scale-es")
    comparisons(page, shot, metric)
    assert not problems, problems


def comparisons(page, shot, metric):
    def element(name):
        return page.locator("#" + name)

    def press(name):
        element(name).click()

    def slider(name, value):
        node = element(name)
        node.fill(str(value))
        expect(node).to_have_value(str(value))

    def csv(name, expected):
        with page.expect_download() as download:
            press(name)
        body = download.value.path().read_text().splitlines()
        assert len(body) == expected, (len(body), expected)
        return body

    # Individual-segment case against the bottom-left scale at 665 px.
    press("language")
    press("trip")
    element("origin").select_option("12983")
    element("destination").select_option("51487")
    press("size-250m")
    metric("tripDirect", "42.76")
    metric("tripClear", "44.75")
    press("size-individual")
    element("origin").select_option("24136")
    element("destination").select_option("59625")
    press("stress")
    for _ in range(2):
        page.evaluate("new Promise(ok => requestAnimationFrame(()=>requestAnimationFrame(ok)))")
        assert page.evaluate("map.fitted")
        press("language")
    press("size-500m")
    press("compare")
    expect(element("sizes")).to_be_hidden()
    expect(element("sharing")).to_be_visible()
    expect(element("report")).to_be_hidden()
    metric("sharedCount", "29")
    metric("perTrip", "10")
    shot("share")
    slider("allowance", 0)
    metric("sharedCount", "188")
    metric("orderExcess", "191")
    metric("orderPercent", "197")
    slider("allowance", 13)
    metric("sharedCount", "17")
    metric("orderExcess", "18")
    element("order").select_option("ratio")
    metric("orderPercent", "17")
    expect(element("shareCheck").locator("option")).to_have_count(18)
    element("shareCheck").select_option("0")
    expect(element("inspect")).to_be_visible()
    expect(element("example")).to_be_hidden()
    press("closeCheck")
    slider("allowance", 24)
    metric("spanNote", "One shared check covers")
    slider("allowance", 25)
    metric("sharedCount", "0")
    expect(element("shareCheck")).to_be_disabled()
    element("order").select_option("independent")
    slider("allowance", 5)
    metric("sharedCount", "76")
    element("allowance").focus()
    page.keyboard.press("ArrowRight")
    metric("sharedCount", "64")
    press("language")
    expect(element("allowance")).to_have_value("6")
    metric("compare", "Comparar")
    shot("share-es")
    press("language")
    plans = csv("exportPlans", 27)
    assert plans[1] == "0,188,191,197"
    assert plans[26] == "25,0,0,0"

    press("extras")
    metric("extraCount", "25")
    metric("singleHits", "2,059")
    metric("pairHits", "1,793")
    metric("extraBenefit", "57.48%")
    shot("upgrades")
    slider("round", 0)
    metric("singleHits", "0")
    metric("pairHits", "0")
    slider("round", 1)
    metric("extraCount", "2")
    metric("pairHits", "724")
    slider("round", 2)
    metric("pairHits", "1,051")
    metric("singleHits", "774")
    slider("round", 13)
    metric("extraCount", "25")
    press("language")
    shot("upgrades-es")
    press("language")
    entries = csv("exportExtras", 3661)
    assert sum(int(row.split(",")[-1]) for row in entries[1:]) == 914696481
    assert sum(int(row.split(",")[-2]) for row in entries[1:]) == 580836671

    press("priorities")
    expect(element("budget")).to_have_value("18300")
    metric("roof", "1.393")
    metric("increase", "23.65")
    metric("maximumChange", "518.13")
    shot("priorities")
    press("rise")
    expect(element("budget")).to_have_value("639")
    slider("budget", 1)
    metric("perRequest", "One check")
    slider("budget", 1306)
    metric("budgetNote", "Exact ratios")
    press("peak")
    expect(element("budget")).to_have_value("3277")
    metric("budgetNote", "peaks")
    slider("budget", 46327)
    metric("increase", "< 0.01 m")
    slider("budget", 61919)
    metric("increase", "0.00")
    press("anchorBudget")
    metric("roof", "1.393")
    press("loses")
    expect(element("planFrom")).to_have_value("20949")
    expect(element("planTo")).to_have_value("60114")
    metric("pairLabel", "20949")
    metric("pairLabel", "60114")
    metric("pairChange", "7,170.95")
    press("gains")
    expect(element("planFrom")).to_have_value("59869")
    expect(element("planTo")).to_have_value("59870")
    metric("pairChange", "6,765.68")
    press("language")
    metric("pairLabel", "59869")
    metric("pairLabel", "59870")
    shot("priorities-es")
    expect(element("planFrom")).to_have_value("59869")
    press("language")
    series = csv("exportSeries", 61921)
    assert series[18301] == "18300,27838239540,7068477,5073035,27846896665,8657125"
    assert series[-1] == "61919,27176652770,7068477,5073035,27176652770,0"
    choices = csv("exportDetail", 3661)
    assert all(sum(int(row.split(",")[n]) for row in choices[1:]) == 18300
               for n in (3, 5, 7))
    press("network")
    expect(element("sizes")).to_be_visible()
    expect(element("size-500m")).to_have_attribute("aria-checked", "true")
    metric("summary", "156")
    press("trip")
    expect(element("origin")).to_have_value("24136")
    expect(element("destination")).to_have_value("59625")


def main():
    if not __debug__:
        raise RuntimeError('Browser assertions require Python without -O')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", type=Path)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    url = args.file.resolve(strict=True).as_uri()
    if args.out:
        args.out.mkdir(exist_ok=True, parents=True)
    with sync_playwright() as p:
        browser = p.chromium.launch()
        for w,h in [(1440,900),(390,844),(320,618),(650,850),(651,850),(665,850),(768,900)]:
            mobile = w < 550
            context = browser.new_context(viewport={"width":w,"height":h},
                    has_touch=mobile, is_mobile=mobile, offline=True, service_workers="block",
                    reduced_motion="reduce" if mobile else "no-preference")
            check(context.new_page(), url, args.out if w in (1440,390) else None, mobile)
            context.close()
            print("Verified width",w,flush=True)
        browser.close()


if __name__ == "__main__":
    main()
