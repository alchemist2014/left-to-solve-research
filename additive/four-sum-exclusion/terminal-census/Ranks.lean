import Mathlib
namespace LastTriple

set_option maxHeartbeats 12000000
set_option maxRecDepth 4000

-- Three fields: fourteen X bits, twelve C bits, five flags.
def pack (x c f : ℕ) : ℕ := x + 16384*(c + 4096*f)

def xhist (s : ℕ) : ℕ := s % 16384

def chist (s : ℕ) : ℕ := s / 16384 % 4096

def flags (s : ℕ) : ℕ := s / 67108864

def bad : ℕ := 2147483648

def initial : List ℕ :=
  [pack 1 9 0, pack 1 11 0, pack 1 13 0, pack 1 15 0]

def stopped (s : ℕ) : Bool :=
  xhist s % 4096 == 0 && chist s == 0

def accepts (s : ℕ) : Bool :=
  stopped s && flags s == 31

def letters : List ℕ := [0,1,2,3]

def cost (s i : ℕ) : ℕ := (i%2)*(1-xhist s / 8192)

def useFlag (f b : ℕ) : ℕ :=
  if b == 0 || f / b % 2 == 1 then 32 else f+b

-- Bits of the four neighbors are in order of offsets 0, 3, 4, 12.
-- A zero in the b3 slot rules out mask 3 on X after time zero.
def charge (f occupied m b3 b6 b10 : ℕ) : ℕ :=
  if f == 32 then 32
  else if occupied == 0 then
    if m == 0 || m == 1 || m == 2 || m == 4 || m == 8 then f else 32
  else if m == 7 || m == 11 || m == 13 || m == 14 then f
  else if m == 3 then useFlag f b3
  else if m == 6 then useFlag f b6
  else if m == 10 then useFlag f b10
  else 32

-- Letter i appends X bit i%2 and C bit i/2. A bad result is no edge.
def advance (s i : ℕ) : ℕ :=
  if stopped s then bad else
    let x := 2*xhist s + i%2
    let c := 2*chist s + i/2
    let mx := c%2 + 2*(c/8%2) + 4*(c/16%2) + 8*(c/4096%2)
    let mc := x/4096%2 + 2*(x/512%2) + 4*(x/256%2) + 8*(x%2)
    let g := charge (flags s) (i%2) mx 0 1 2
    let h := charge g (c/4096) mc 4 8 16
    if h == 32 then bad else pack (x%16384) (c%4096) h

-- Starting just after time zero, accumulated mark count and cost both equal one.
inductive Reach : ℕ → ℕ → ℕ → Prop where
  | start (s : ℕ) (hs : s ∈ initial) : Reach s 1 1
  | step (s n d i : ℕ) (old : Reach s n d) (hi : i ∈ letters)
      (legal : advance s i ≠ bad) :
      Reach (advance s i) (n + i%2) (d + cost s i)

-- Tag zero means outside the table. Tag one blocks all accepting continuations.
-- The other tags store 7 times the upper potential plus the residue.
inductive Index where
  | nil
  | node (key tag : ℕ) (l r : Index)

def readTag (t : Index) (s : ℕ) : ℕ :=
  match t with
  | .nil => 0
  | .node k v l r =>
    if s = k then v else if s < k then readTag l s else readTag r s

def audit (p : ℕ → ℕ → Bool) (t : Index) : Bool :=
  match t with
  | .nil => true
  | .node k v l r => p k v && (audit p l && audit p r)

def certificate : Index :=
  (.node 1300596418 1
    (.node 650183456 1
     (.node 90226832 1
      (.node 37847296 1
       (.node 9437248 1
        (.node 1458185 1
         (.node 507907 1
          (.node 245761 1
           (.node 180225 1 (.node 147457 1 .nil .nil) (.node 212993 8 .nil .nil))
           (.node 360450 1 (.node 294914 1 .nil .nil) (.node 442371 16 .nil .nil)))
          (.node 884742 16
           (.node 606212 1 (.node 589828 1 .nil .nil) (.node 720900 1 .nil .nil))
           (.node 1179656 1 (.node 1032199 1 .nil .nil) (.node 1212424 1 .nil .nil))))
         (.node 4718624 1
          (.node 2424848 1
           (.node 2080783 1 (.node 1769484 16 .nil .nil) (.node 2359312 1 .nil .nil))
           (.node 3555353 1 (.node 2916370 1 .nil .nil) (.node 4177951 1 .nil .nil)))
          (.node 5849124 1
           (.node 4849696 1 (.node 4735008 1 .nil .nil) (.node 5832740 1 .nil .nil))
           (.node 8372287 1 (.node 7110706 1 .nil .nil) .nil))))
        (.node 18972800 1
         (.node 14237796 1
          (.node 9699392 1
           (.node 9470016 1 (.node 9453632 1 .nil .nil) (.node 9486400 1 .nil .nil))
           (.node 11698248 1 (.node 11665480 1 .nil .nil) (.node 14221412 1 .nil .nil)))
          (.node 18907264 1
           (.node 18874496 1 (.node 16760959 1 .nil .nil) (.node 18890880 1 .nil .nil))
           (.node 18940032 1 (.node 18923648 1 .nil .nil) (.node 18956416 1 .nil .nil))))
         (.node 33538303 1
          (.node 23330960 1
           (.node 19398784 1 (.node 18989184 1 .nil .nil) (.node 19415168 1 .nil .nil))
           (.node 28442824 1 (.node 23396496 1 .nil .nil) (.node 28475592 1 .nil .nil)))
          (.node 37798144 1
           (.node 37765376 1 (.node 37748992 1 .nil .nil) (.node 37781760 1 .nil .nil))
           (.node 37830912 1 (.node 37814528 1 .nil .nil) .nil)))))
       (.node 71254047 1
        (.node 67534851 1
         (.node 38830336 1
          (.node 37945600 1
           (.node 37880064 1 (.node 37863680 1 .nil .nil) (.node 37912832 1 .nil .nil))
           (.node 38797568 1 (.node 37978368 1 .nil .nil) (.node 38813952 1 .nil .nil)))
          (.node 46792992 1
           (.node 46661920 1 (.node 38846720 1 .nil .nil) (.node 46678304 1 .nil .nil))
           (.node 56885648 1 (.node 46809889 1 .nil .nil) (.node 56951184 1 .nil .nil))))
         (.node 69156879 1
          (.node 68124679 1
           (.node 67960838 1 (.node 67600387 1 .nil .nil) (.node 68108295 1 .nil .nil))
           (.node 68812812 1 (.node 68550665 1 .nil .nil) (.node 69124111 1 .nil .nil)))
          (.node 70647833 24
           (.node 69992466 1 (.node 69173263 1 .nil .nil) (.node 70516760 1 .nil .nil))
           (.node 71221279 1 (.node 71139358 1 .nil .nil) .nil))))
        (.node 80740448 1
         (.node 75333694 1
          (.node 73924656 1
           (.node 72876068 1 (.node 71270431 1 .nil .nil) (.node 72892452 1 .nil .nil))
           (.node 74186802 24 (.node 73941040 1 .nil .nil) (.node 75169852 1 .nil .nil)))
          (.node 78643272 1
           (.node 75448383 1 (.node 75415615 1 .nil .nil) (.node 75464767 1 .nil .nil))
           (.node 78676040 1 (.node 78659656 1 .nil .nil) (.node 78692424 1 .nil .nil))))
         (.node 83722366 1
          (.node 81264740 1
           (.node 80773216 1 (.node 80756832 1 .nil .nil) (.node 80789600 1 .nil .nil))
           (.node 83247225 1 (.node 81281124 24 .nil .nil) (.node 83558524 1 .nil .nil)))
          (.node 90177680 1
           (.node 83837055 1 (.node 83804287 1 .nil .nil) (.node 83853439 1 .nil .nil))
           (.node 90210448 1 (.node 90194064 1 .nil .nil) .nil))))))
      (.node 123732368 1
       (.node 109445889 1
        (.node 95453384 24
         (.node 94404800 1
          (.node 90292368 1
           (.node 90259600 1 (.node 90243216 1 .nil .nil) (.node 90275984 1 .nil .nil))
           (.node 94372032 1 (.node 93822543 1 .nil .nil) (.node 94388416 1 .nil .nil)))
          (.node 94470336 1
           (.node 94437568 1 (.node 94421184 1 .nil .nil) (.node 94453952 1 .nil .nil))
           (.node 95420616 1 (.node 94486720 1 .nil .nil) (.node 95437000 1 .nil .nil))))
         (.node 100630783 1
          (.node 100335868 1
           (.node 99385586 1 (.node 95469768 1 .nil .nil) (.node 100024569 1 .nil .nil))
           (.node 100581631 1 (.node 100499710 1 .nil .nil) (.node 100614399 1 .nil .nil)))
          (.node 109298433 1
           (.node 109232897 1 (.node 109200129 1 .nil .nil) (.node 109265665 1 .nil .nil))
           (.node 109396737 1 (.node 109331201 1 .nil .nil) .nil))))
        (.node 113475872 1
         (.node 113344800 1
          (.node 113279264 1
           (.node 113246496 1 (.node 109511425 1 .nil .nil) (.node 113262880 1 .nil .nil))
           (.node 113312032 1 (.node 113295648 1 .nil .nil) (.node 113328416 1 .nil .nil)))
          (.node 113410336 1
           (.node 113377568 1 (.node 113361184 1 .nil .nil) (.node 113394465 32 .nil .nil))
           (.node 113443104 1 (.node 113427233 1 .nil .nil) (.node 113460001 1 .nil .nil))))
         (.node 121717120 1
          (.node 121651584 1
           (.node 114020135 1 (.node 113492769 1 .nil .nil) (.node 121635200 1 .nil .nil))
           (.node 121684352 1 (.node 121667968 1 .nil .nil) (.node 121700736 1 .nil .nil)))
          (.node 121799040 1
           (.node 121749888 1 (.node 121733504 1 .nil .nil) (.node 121766272 1 .nil .nil))
           (.node 121864576 1 (.node 121831808 1 .nil .nil) .nil)))))
       (.node 243434241 1
        (.node 132993015 1
         (.node 124045203 1
          (.node 123797904 24
           (.node 123765136 1 (.node 123748752 1 .nil .nil) (.node 123781520 1 .nil .nil))
           (.node 123830672 1 (.node 123814288 1 .nil .nil) (.node 123847056 1 .nil .nil)))
          (.node 131662308 1
           (.node 129123273 1 (.node 124110739 1 .nil .nil) (.node 129156041 1 .nil .nil))
           (.node 132925427 1 (.node 131678692 1 .nil .nil) (.node 132940274 1 .nil .nil))))
         (.node 224142582 1
          (.node 133907453 1
           (.node 133597179 1 (.node 133563385 1 .nil .nil) (.node 133890556 1 .nil .nil))
           (.node 181011233 1 (.node 134054398 1 .nil .nil) (.node 212742779 1 .nil .nil)))
          (.node 228007503 1
           (.node 225481688 1 (.node 225448920 1 .nil .nil) (.node 227925583 1 .nil .nil))
           (.node 243401473 1 (.node 240597309 1 .nil .nil) .nil))))
        (.node 263324617 1
         (.node 247694113 1
          (.node 246958572 1
           (.node 243499777 1 (.node 243467009 1 .nil .nil) (.node 246942188 1 .nil .nil))
           (.node 247628577 1 (.node 247595809 1 .nil .nil) (.node 247661345 1 .nil .nil)))
          (.node 258230163 1
           (.node 248221479 1 (.node 248172327 1 .nil .nil) (.node 254524574 1 .nil .nil))
           (.node 263274460 1 (.node 258295699 1 .nil .nil) .nil)))
         (.node 630423117 1
          (.node 267782139 1
           (.node 265854958 1 (.node 263357385 1 .nil .nil) (.node 267145207 1 .nil .nil))
           (.node 583533344 1 (.node 268108797 1 .nil .nil) (.node 630414925 1 .nil .nil)))
          (.node 646021888 1
           (.node 645956352 1 (.node 645923584 1 .nil .nil) (.node 645989120 1 .nil .nil))
           (.node 650150688 1 (.node 650117920 1 .nil .nil) .nil)))))))
     (.node 1175407623 1
      (.node 1126812806 1
       (.node 1090962435 1
        (.node 1032928844 1
         (.node 668533732 1
          (.node 660918163 1
           (.node 650743590 1 (.node 650216224 1 .nil .nil) (.node 650747686 1 .nil .nil))
           (.node 665995209 1 (.node 665919436 1 .nil .nil) (.node 668504038 1 .nil .nil)))
          (.node 784899878 1
           (.node 764624461 1 (.node 764616269 1 .nil .nil) (.node 784895782 1 .nil .nil))
           (.node 800196553 1 (.node 795103123 1 .nil .nil) (.node 1032920652 1 .nil .nil))))
         (.node 1082475009 1
          (.node 1082311169 1
           (.node 1059208344 1 (.node 1044674865 1 .nil .nil) (.node 1082278401 1 .nil .nil))
           (.node 1082376705 1 (.node 1082343937 1 .nil .nil) (.node 1082409473 1 .nil .nil)))
          (.node 1084731931 1
           (.node 1082589697 1 (.node 1082524161 1 .nil .nil) (.node 1084666395 1 .nil .nil))
           (.node 1090880514 1 (.node 1090814978 1 .nil .nil) .nil))))
        (.node 1108412420 1
         (.node 1095722039 1
          (.node 1091208194 1
           (.node 1091077122 1 (.node 1091027971 1 .nil .nil) (.node 1091093506 1 .nil .nil))
           (.node 1091453955 1 (.node 1091306498 1 .nil .nil) (.node 1095574582 1 .nil .nil)))
          (.node 1107904516 1
           (.node 1100269123 1 (.node 1100235329 1 .nil .nil) (.node 1107888132 1 .nil .nil))
           (.node 1108183046 1 (.node 1108019204 1 .nil .nil) (.node 1108330503 1 .nil .nil))))
         (.node 1112758541 1
          (.node 1108674564 1
           (.node 1108445188 1 (.node 1108428804 1 .nil .nil) (.node 1108461572 1 .nil .nil))
           (.node 1108887556 1 (.node 1108871172 1 .nil .nil) (.node 1109166086 1 .nil .nil)))
          (.node 1126728834 1
           (.node 1117390956 1 (.node 1112791309 1 .nil .nil) (.node 1117702255 1 .nil .nil))
           (.node 1126796422 1 (.node 1126745218 1 .nil .nil) .nil)))))
       (.node 1161662686 51
        (.node 1154680940 1
         (.node 1146889270 1
          (.node 1144320539 1
           (.node 1143452187 49 (.node 1143386651 1 .nil .nil) (.node 1143878171 1 .nil .nil))
           (.node 1145906230 1 (.node 1144877599 1 .nil .nil) (.node 1146053687 50 .nil .nil)))
          (.node 1150945388 1
           (.node 1147790390 1 (.node 1147774006 1 .nil .nil) (.node 1148888126 1 .nil .nil))
           (.node 1152911468 1 (.node 1151256687 51 .nil .nil) (.node 1152927852 1 .nil .nil))))
         (.node 1158120451 1
          (.node 1157940739 1
           (.node 1156909180 1 (.node 1154713708 1 .nil .nil) (.node 1156973433 52 .nil .nil))
           (.node 1158054915 1 (.node 1158006275 1 .nil .nil) (.node 1158055427 1 .nil .nil)))
          (.node 1158546435 1
           (.node 1158333955 1 (.node 1158120963 1 .nil .nil) (.node 1158432259 1 .nil .nil))
           (.node 1161040088 1 (.node 1158546947 1 .nil .nil) .nil))))
        (.node 1166444099 1
         (.node 1166230081 1
          (.node 1165005016 1
           (.node 1164972248 1 (.node 1162814519 1 .nil .nil) (.node 1164988632 1 .nil .nil))
           (.node 1166164545 1 (.node 1165021400 1 .nil .nil) (.node 1166197313 1 .nil .nil)))
          (.node 1166335555 54
           (.node 1166295617 1 (.node 1166262849 1 .nil .nil) (.node 1166329411 40 .nil .nil))
           (.node 1166394947 1 (.node 1166361153 1 .nil .nil) (.node 1166410305 1 .nil .nil))))
         (.node 1173096178 52
          (.node 1170391905 1
           (.node 1166509635 1 (.node 1166475841 1 .nil .nil) (.node 1170359137 1 .nil .nil))
           (.node 1170457441 1 (.node 1170424673 1 .nil .nil) (.node 1172967672 1 .nil .nil)))
          (.node 1175259142 1
           (.node 1175047174 1 (.node 1175030790 1 .nil .nil) (.node 1175161862 1 .nil .nil))
           (.node 1175406599 1 (.node 1175260166 1 .nil .nil) .nil))))))
      (.node 1225212931 1
       (.node 1191691395 1
        (.node 1182474684 51
         (.node 1176013830 1
          (.node 1175705869 48
           (.node 1175673101 1 (.node 1175422983 1 .nil .nil) (.node 1175681293 1 .nil .nil))
           (.node 1175817222 1 (.node 1175714061 55 .nil .nil) (.node 1175918861 1 .nil .nil)))
          (.node 1176243206 1
           (.node 1176131853 1 (.node 1176030214 1 .nil .nil) (.node 1176242182 1 .nil .nil))
           (.node 1181229488 1 (.node 1176410383 1 .nil .nil) (.node 1181245872 1 .nil .nil))))
         (.node 1189159344 1
          (.node 1189093808 1
           (.node 1184794735 1 (.node 1184778351 1 .nil .nil) (.node 1187147553 53 .nil .nil))
           (.node 1189126576 1 (.node 1189110192 1 .nil .nil) (.node 1189142960 1 .nil .nil)))
          (.node 1191478402 1
           (.node 1189192112 1 (.node 1189175728 1 .nil .nil) (.node 1189208496 1 .nil .nil))
           (.node 1191625859 1 (.node 1191543938 1 .nil .nil) .nil))))
        (.node 1199933122 1
         (.node 1191939206 1
          (.node 1191820422 54
           (.node 1191756930 1 (.node 1191740546 1 .nil .nil) (.node 1191808134 40 .nil .nil))
           (.node 1191836806 54 (.node 1191824518 40 .nil .nil) (.node 1191871618 1 .nil .nil)))
          (.node 1192184967 1
           (.node 1192037510 1 (.node 1191969922 1 .nil .nil) (.node 1192117379 1 .nil .nil))
           (.node 1197553552 52 (.node 1197488016 1 .nil .nil) (.node 1199867586 1 .nil .nil))))
         (.node 1216545281 1
          (.node 1205341668 1
           (.node 1202756552 52 (.node 1202723784 1 .nil .nil) (.node 1205084656 1 .nil .nil))
           (.node 1216479745 1 (.node 1205358052 52 .nil .nil) (.node 1216512513 1 .nil .nil)))
          (.node 1224999938 1
           (.node 1218851355 1 (.node 1216578049 1 .nil .nil) (.node 1218916891 1 .nil .nil))
           (.node 1225147395 1 (.node 1225065474 1 .nil .nil) .nil)))))
       (.node 1287865185 1
        (.node 1277571611 49
         (.node 1242482695 1
          (.node 1242040324 1
           (.node 1229874231 1 (.node 1229726774 1 .nil .nil) (.node 1234454083 1 .nil .nil))
           (.node 1242171396 1 (.node 1242056708 1 .nil .nil) (.node 1242335238 1 .nil .nil)))
          (.node 1251493996 1
           (.node 1246992653 1 (.node 1246959885 1 .nil .nil) (.node 1251477612 1 .nil .nil))
           (.node 1260948614 1 (.node 1251772526 1 .nil .nil) (.node 1260964998 1 .nil .nil))))
         (.node 1281942582 1
          (.node 1280058422 49
           (.node 1277882907 1 (.node 1277637147 1 .nil .nil) (.node 1278505499 1 .nil .nil))
           (.node 1280681014 1 (.node 1280205879 1 .nil .nil) (.node 1281926198 1 .nil .nil)))
          (.node 1286277228 1
           (.node 1285048428 1 (.node 1285032044 49 .nil .nil) (.node 1285326958 1 .nil .nil))
           (.node 1287832417 1 (.node 1287799649 1 .nil .nil) .nil))))
        (.node 1294995672 49
         (.node 1292125699 1
          (.node 1288800364 1
           (.node 1288767596 1 (.node 1287897953 1 .nil .nil) (.node 1288783980 1 .nil .nil))
           (.node 1290027889 1 (.node 1288816748 1 .nil .nil) (.node 1290093425 1 .nil .nil)))
          (.node 1292305411 1
           (.node 1292239875 1 (.node 1292191235 1 .nil .nil) (.node 1292240387 1 .nil .nil))
           (.node 1292535299 1 (.node 1292305923 1 .nil .nil) .nil)))
         (.node 1300398657 1
          (.node 1295585500 1
           (.node 1295028440 1 (.node 1295012056 1 .nil .nil) (.node 1295044824 1 .nil .nil))
           (.node 1296966711 1 (.node 1295601884 1 .nil .nil) (.node 1300365889 1 .nil .nil)))
          (.node 1300520515 1
           (.node 1300464193 1 (.node 1300431425 1 .nil .nil) (.node 1300514371 1 .nil .nil))
           (.node 1300579907 1 (.node 1300530882 1 .nil .nil) .nil))))))))
    (.node 2080485376 1
     (.node 1812392963 1
      (.node 1334922692 1
       (.node 1314939312 1
        (.node 1309314054 1
         (.node 1304593249 1
          (.node 1302499544 1
           (.node 1300694595 1 (.node 1300629059 1 .nil .nil) (.node 1302466776 1 .nil .nil))
           (.node 1302565080 1 (.node 1302532312 1 .nil .nil) (.node 1304560481 1 .nil .nil)))
          (.node 1305003746 1
           (.node 1304658785 1 (.node 1304626017 1 .nil .nil) (.node 1304987362 1 .nil .nil))
           (.node 1309182982 1 (.node 1305118434 1 .nil .nil) (.node 1309199366 1 .nil .nil))))
         (.node 1309907213 1
          (.node 1309559815 1
           (.node 1309412358 1 (.node 1309411334 1 .nil .nil) (.node 1309558791 1 .nil .nil))
           (.node 1309874445 48 (.node 1309575175 1 .nil .nil) (.node 1309882637 55 .nil .nil)))
          (.node 1310333197 1
           (.node 1310002182 1 (.node 1309915405 1 .nil .nil) (.node 1310021901 1 .nil .nil))
           (.node 1314922928 49 (.node 1310513423 1 .nil .nil) .nil))))
        (.node 1325960326 1
         (.node 1316135352 1
          (.node 1315004848 1
           (.node 1314972080 1 (.node 1314955696 1 .nil .nil) (.node 1314988464 1 .nil .nil))
           (.node 1315037616 1 (.node 1315021232 1 .nil .nil) (.node 1316102584 1 .nil .nil)))
          (.node 1325663362 1
           (.node 1318848622 1 (.node 1317684065 1 .nil .nil) (.node 1321348897 1 .nil .nil))
           (.node 1325810819 1 (.node 1325728898 1 .nil .nil) (.node 1325876355 1 .nil .nil))))
         (.node 1326189702 1
          (.node 1325993348 1
           (.node 1325976710 1 (.node 1325972614 1 .nil .nil) (.node 1325988998 1 .nil .nil))
           (.node 1326091398 1 (.node 1326009732 1 .nil .nil) (.node 1326124420 1 .nil .nil)))
          (.node 1334052546 1
           (.node 1329865136 1 (.node 1326337159 1 .nil .nil) (.node 1329930672 1 .nil .nil))
           (.node 1334906308 1 (.node 1334118082 1 .nil .nil) .nil)))))
       (.node 1707115360 1
        (.node 1681384479 1
         (.node 1573687538 1
          (.node 1547285022 1
           (.node 1334955460 1 (.node 1334939076 1 .nil .nil) (.node 1335168452 1 .nil .nil))
           (.node 1556860711 1 (.node 1551049788 1 .nil .nil) (.node 1558595705 1 .nil .nil)))
          (.node 1597162441 1
           (.node 1583728531 1 (.node 1583662995 1 .nil .nil) (.node 1597129673 1 .nil .nil))
           (.node 1603887588 1 (.node 1603871204 1 .nil .nil) (.node 1679553039 1 .nil .nil))))
         (.node 1703036481 1
          (.node 1694647809 1
           (.node 1691353952 1 (.node 1685047359 1 .nil .nil) (.node 1691386720 1 .nil .nil))
           (.node 1694713345 1 (.node 1694660097 1 .nil .nil) (.node 1694725633 1 .nil .nil)))
          (.node 1705051840 1
           (.node 1704986304 1 (.node 1703102017 1 .nil .nil) (.node 1705002688 1 .nil .nil))
           (.node 1707082592 1 (.node 1705068224 1 .nil .nil) .nil))))
        (.node 1732267392 1
         (.node 1719671552 1
          (.node 1711582210 1
           (.node 1707180896 1 (.node 1707148128 1 .nil .nil) (.node 1711574018 1 .nil .nil))
           (.node 1711729667 1 (.node 1711721475 1 .nil .nil) (.node 1712183559 1 .nil .nil)))
          (.node 1723871008 1
           (.node 1719737088 1 (.node 1719704320 1 .nil .nil) (.node 1719769856 1 .nil .nil))
           (.node 1728498819 1 (.node 1728351362 1 .nil .nil) (.node 1732251008 1 .nil .nil))))
         (.node 1736525504 1
          (.node 1732414848 1
           (.node 1732300160 1 (.node 1732283776 1 .nil .nil) (.node 1732382080 1 .nil .nil))
           (.node 1736459968 1 (.node 1736443584 1 .nil .nil) (.node 1736509120 1 .nil .nil)))
          (.node 1812100609 1
           (.node 1736640192 1 (.node 1736574656 1 .nil .nil) (.node 1739064288 1 .nil .nil))
           (.node 1812245506 1 (.node 1812166145 1 .nil .nil) .nil))))))
      (.node 1846024960 1
       (.node 1828914689 1
        (.node 1819199551 1
         (.node 1814306832 1
          (.node 1813131272 1
           (.node 1812551684 1 (.node 1812535300 1 .nil .nil) (.node 1812830214 1 .nil .nil))
           (.node 1813721100 1 (.node 1813164040 1 .nil .nil) (.node 1813754383 1 .nil .nil)))
          (.node 1816657952 1
           (.node 1815502873 1 (.node 1814372368 1 .nil .nil) (.node 1815569439 1 .nil .nil))
           (.node 1816789024 1 (.node 1816674336 1 .nil .nil) (.node 1819050034 1 .nil .nil))))
         (.node 1824588640 1
          (.node 1821425728 1
           (.node 1821392960 1 (.node 1821376576 1 .nil .nil) (.node 1821409344 1 .nil .nil))
           (.node 1824523104 49 (.node 1821638720 1 .nil .nil) (.node 1824555872 1 .nil .nil)))
          (.node 1826459774 1
           (.node 1826160740 1 (.node 1824621408 1 .nil .nil) (.node 1826177124 1 .nil .nil))
           (.node 1828861441 1 (.node 1828849153 1 .nil .nil) .nil))))
        (.node 1837237825 1
         (.node 1830912128 1
          (.node 1830846592 1
           (.node 1830813824 1 (.node 1828926977 1 .nil .nil) (.node 1830830208 1 .nil .nil))
           (.node 1830879360 1 (.node 1830862976 1 .nil .nil) (.node 1830895744 1 .nil .nil)))
          (.node 1837106880 49
           (.node 1831338112 1 (.node 1830928512 1 .nil .nil) (.node 1831354496 1 .nil .nil))
           (.node 1837172416 1 (.node 1837123264 1 .nil .nil) (.node 1837188800 1 .nil .nil))))
         (.node 1845533440 1
          (.node 1840382152 1
           (.node 1837303361 1 (.node 1837237952 1 .nil .nil) (.node 1837303488 1 .nil .nil))
           (.node 1840980220 1 (.node 1840414920 1 .nil .nil) (.node 1845500672 49 .nil .nil)))
          (.node 1845767170 1
           (.node 1845598976 1 (.node 1845566208 1 .nil .nil) (.node 1845758978 1 .nil .nil))
           (.node 1845914627 1 (.node 1845906435 1 .nil .nil) .nil)))))
       (.node 1962948096 1
        (.node 1850769664 1
         (.node 1849786624 1
          (.node 1849721088 1
           (.node 1849688320 1 (.node 1846335751 1 .nil .nil) (.node 1849704704 1 .nil .nil))
           (.node 1849753856 1 (.node 1849737472 1 .nil .nil) (.node 1849770240 1 .nil .nil)))
          (.node 1849884928 1
           (.node 1849819392 1 (.node 1849803008 1 .nil .nil) (.node 1849852160 1 .nil .nil))
           (.node 1850736896 1 (.node 1849917696 1 .nil .nil) (.node 1850753280 1 .nil .nil))))
         (.node 1862405504 1
          (.node 1862274432 49
           (.node 1854407520 1 (.node 1850786048 1 .nil .nil) (.node 1858749217 1 .nil .nil))
           (.node 1862307200 1 (.node 1862290816 1 .nil .nil) (.node 1862323584 1 .nil .nil)))
          (.node 1862683779 1
           (.node 1862536322 1 (.node 1862438272 1 .nil .nil) (.node 1862536576 1 .nil .nil))
           (.node 1868890512 1 (.node 1868824976 1 .nil .nil) .nil))))
        (.node 2080413696 1
         (.node 2080380928 49
          (.node 1979739136 1
           (.node 1971330624 1 (.node 1963013632 1 .nil .nil) (.node 1979722752 1 .nil .nil))
           (.node 1996504192 1 (.node 1979853824 1 .nil .nil) (.node 1996520576 1 .nil .nil)))
          (.node 2080397312 1
           (.node 2080387072 49 (.node 2080386048 49 .nil .nil) (.node 2080388608 49 .nil .nil))
           (.node 2080403456 1 (.node 2080402432 1 .nil .nil) .nil)))
         (.node 2080452608 1
          (.node 2080432128 1
           (.node 2080419840 1 (.node 2080415744 1 .nil .nil) (.node 2080430080 1 .nil .nil))
           (.node 2080440320 1 (.node 2080436224 1 .nil .nil) (.node 2080448512 1 .nil .nil)))
          (.node 2080468992 1
           (.node 2080456704 1 (.node 2080454144 1 .nil .nil) (.node 2080464896 1 .nil .nil))
           (.node 2080481280 1 (.node 2080473088 1 .nil .nil) .nil)))))))
     (.node 2097192960 1
      (.node 2084624384 1
       (.node 2081464320 1
        (.node 2080784385 1
         (.node 2080546816 1
          (.node 2080505856 1
           (.node 2080497664 1 (.node 2080489472 1 .nil .nil) (.node 2080501760 1 .nil .nil))
           (.node 2080517120 1 (.node 2080514048 1 .nil .nil) (.node 2080538624 1 .nil .nil)))
          (.node 2080612352 1
           (.node 2080579584 1 (.node 2080571392 1 .nil .nil) (.node 2080604160 1 .nil .nil))
           (.node 2080643072 1 (.node 2080636928 1 .nil .nil) (.node 2080702464 1 .nil .nil))))
         (.node 2081341443 1
          (.node 2080915456 1
           (.node 2080899072 1 (.node 2080849921 1 .nil .nil) (.node 2080911360 1 .nil .nil))
           (.node 2081030144 1 (.node 2080927744 1 .nil .nil) (.node 2081193986 1 .nil .nil)))
          (.node 2081439744 1
           (.node 2081431552 1 (.node 2081423360 1 .nil .nil) (.node 2081437184 1 .nil .nil))
           (.node 2081456128 1 (.node 2081447936 1 .nil .nil) .nil))))
        (.node 2082570240 1
         (.node 2082471936 1
          (.node 2082013188 1
           (.node 2081480704 1 (.node 2081472512 1 .nil .nil) (.node 2081685504 1 .nil .nil))
           (.node 2082058766 1 (.node 2082029572 1 .nil .nil) (.node 2082308102 1 .nil .nil)))
          (.node 2082504704 1
           (.node 2082488320 1 (.node 2082483200 1 .nil .nil) (.node 2082499584 1 .nil .nil))
           (.node 2082537472 1 (.node 2082521088 1 .nil .nil) (.node 2082553856 1 .nil .nil))))
         (.node 2084569088 1
          (.node 2083651592 1
           (.node 2082996224 1 (.node 2082586624 1 .nil .nil) (.node 2083012608 1 .nil .nil))
           (.node 2083726364 1 (.node 2083684360 1 .nil .nil) (.node 2084241420 1 .nil .nil)))
          (.node 2084601856 1
           (.node 2084585472 1 (.node 2084575232 1 .nil .nil) (.node 2084591616 1 .nil .nil))
           (.node 2084618240 1 (.node 2084608000 1 .nil .nil) .nil)))))
       (.node 2088878080 1
        (.node 2088124441 1
         (.node 2084798464 1
          (.node 2084683776 1
           (.node 2084651008 1 (.node 2084634624 1 .nil .nil) (.node 2084667392 1 .nil .nil))
           (.node 2084732928 1 (.node 2084700160 1 .nil .nil) (.node 2084765696 1 .nil .nil)))
          (.node 2085666816 1
           (.node 2085634048 1 (.node 2085617664 1 .nil .nil) (.node 2085650432 1 .nil .nil))
           (.node 2086993936 1 (.node 2086928400 1 .nil .nil) (.node 2087077945 1 .nil .nil))))
         (.node 2088824832 1
          (.node 2088792064 1
           (.node 2088775680 1 (.node 2088763392 1 .nil .nil) (.node 2088779776 1 .nil .nil))
           (.node 2088808448 1 (.node 2088796160 1 .nil .nil) (.node 2088812544 1 .nil .nil)))
          (.node 2088857600 1
           (.node 2088841216 1 (.node 2088828928 1 .nil .nil) (.node 2088845312 1 .nil .nil))
           (.node 2088873984 1 (.node 2088861696 1 .nil .nil) .nil))))
        (.node 2090958848 1
         (.node 2089172993 1
          (.node 2088960000 1
           (.node 2088894464 1 (.node 2088890368 1 .nil .nil) (.node 2088927232 1 .nil .nil))
           (.node 2089025536 1 (.node 2088992768 1 .nil .nil) (.node 2089091072 1 .nil .nil)))
          (.node 2090893312 1
           (.node 2090860544 1 (.node 2089238529 1 .nil .nil) (.node 2090876928 1 .nil .nil))
           (.node 2090926080 1 (.node 2090909696 1 .nil .nil) (.node 2090942464 1 .nil .nil))))
         (.node 2093781106 1
          (.node 2093498400 1
           (.node 2091676211 1 (.node 2090975232 1 .nil .nil) (.node 2093482016 1 .nil .nil))
           (.node 2093613088 1 (.node 2093584166 1 .nil .nil) (.node 2093664035 1 .nil .nil)))
          (.node 2097168384 1
           (.node 2097152000 1 (.node 2095874098 1 .nil .nil) (.node 2097160192 1 .nil .nil))
           (.node 2097184768 1 (.node 2097176576 1 .nil .nil) .nil))))))
      (.node 2114027520 1
       (.node 2101395456 1
        (.node 2097356800 1
         (.node 2097258496 1
          (.node 2097225728 1
           (.node 2097209344 1 (.node 2097201152 1 .nil .nil) (.node 2097217536 1 .nil .nil))
           (.node 2097242112 1 (.node 2097233920 1 .nil .nil) (.node 2097250304 1 .nil .nil)))
          (.node 2097291264 1
           (.node 2097274880 1 (.node 2097266688 1 .nil .nil) (.node 2097283072 1 .nil .nil))
           (.node 2097324032 1 (.node 2097315840 1 .nil .nil) (.node 2097348608 1 .nil .nil))))
         (.node 2097692672 1
          (.node 2097479680 1
           (.node 2097389568 1 (.node 2097381376 1 .nil .nil) (.node 2097414144 1 .nil .nil))
           (.node 2097627137 1 (.node 2097561601 1 .nil .nil) (.node 2097676288 1 .nil .nil)))
          (.node 2101346304 1
           (.node 2097971202 1 (.node 2097807360 1 .nil .nil) (.node 2098118659 1 .nil .nil))
           (.node 2101379072 1 (.node 2101362688 1 .nil .nil) .nil))))
        (.node 2106605632 1
         (.node 2101575680 1
          (.node 2101460992 1
           (.node 2101428224 1 (.node 2101411840 1 .nil .nil) (.node 2101444608 1 .nil .nil))
           (.node 2101510144 1 (.node 2101477376 1 .nil .nil) (.node 2101542912 1 .nil .nil)))
          (.node 2103628185 1
           (.node 2102977638 1 (.node 2102961254 1 .nil .nil) (.node 2103595417 1 .nil .nil))
           (.node 2103693721 1 (.node 2103660953 1 .nil .nil) (.node 2106589248 1 .nil .nil))))
         (.node 2111389796 1
          (.node 2106953286 1
           (.node 2106638400 1 (.node 2106622016 1 .nil .nil) (.node 2106851392 1 .nil .nil))
           (.node 2107203812 1 (.node 2107187428 1 .nil .nil) (.node 2111373412 1 .nil .nil)))
          (.node 2113978368 1
           (.node 2113945600 1 (.node 2113929216 1 .nil .nil) (.node 2113961984 1 .nil .nil))
           (.node 2114011136 1 (.node 2113994752 1 .nil .nil) .nil)))))
       (.node 2122399744 1
        (.node 2114994176 1
         (.node 2114338817 1
          (.node 2114125824 1
           (.node 2114060288 1 (.node 2114043904 1 .nil .nil) (.node 2114093056 1 .nil .nil))
           (.node 2114191360 1 (.node 2114158592 1 .nil .nil) (.node 2114256896 1 .nil .nil)))
          (.node 2114584576 1
           (.node 2114453504 1 (.node 2114404353 1 .nil .nil) (.node 2114469888 1 .nil .nil))
           (.node 2114895875 1 (.node 2114748418 1 .nil .nil) (.node 2114977792 1 .nil .nil))))
         (.node 2120500113 1
          (.node 2115567620 1
           (.node 2115026944 1 (.node 2115010560 1 .nil .nil) (.node 2115239936 1 .nil .nil))
           (.node 2115862534 1 (.node 2115584004 1 .nil .nil) (.node 2119579929 1 .nil .nil)))
          (.node 2122350592 1
           (.node 2122317824 1 (.node 2120565649 1 .nil .nil) (.node 2122334208 1 .nil .nil))
           (.node 2122383360 1 (.node 2122366976 1 .nil .nil) .nil))))
        (.node 2132803712 1
         (.node 2122645504 1
          (.node 2122481664 1
           (.node 2122432512 1 (.node 2122416128 1 .nil .nil) (.node 2122448896 1 .nil .nil))
           (.node 2122547200 1 (.node 2122514432 1 .nil .nil) (.node 2122579968 1 .nil .nil)))
          (.node 2125547724 1
           (.node 2122792961 1 (.node 2122727425 1 .nil .nil) (.node 2125531340 1 .nil .nil))
           (.node 2125580492 1 (.node 2125564108 1 .nil .nil) .nil)))
         (.node 2133328000 1
          (.node 2132869248 1
           (.node 2132836480 1 (.node 2132820096 1 .nil .nil) (.node 2132852864 1 .nil .nil))
           (.node 2132902016 1 (.node 2132885632 1 .nil .nil) (.node 2132918400 1 .nil .nil)))
          (.node 2134016456 1
           (.node 2133531788 1 (.node 2133344384 1 .nil .nil) (.node 2133983688 1 .nil .nil))
           (.node 2142404808 1 (.node 2142372040 1 .nil .nil) .nil)))))))))

def tag (s : ℕ) : ℕ := readTag certificate s

def testEdge (s q i : ℕ) : Bool :=
  let y := advance s i
  if y = bad then true else
    let r := tag y
    decide (r ≠ 0 ∧ (r = 1 ∨ (q ≠ 1 ∧
      q/7 + cost s i ≤ r/7 ∧ (q%7 + i%2)%7 = r%7)))

def testNode (s q : ℕ) : Bool :=
  (if accepts s then decide (q ≠ 1 ∧ q/7 ≤ 7 ∧ q%7 = 0) else true)
    && letters.all (testEdge s q)

def invariant (s n d : ℕ) : Prop :=
  tag s ≠ 0 ∧ (tag s = 1 ∨ (d ≤ tag s / 7 ∧ n % 7 = tag s % 7))

theorem checked : audit testNode certificate = true := by decide +kernel

theorem startsChecked :
    initial.all (fun s => decide (tag s ≠ 0 ∧
      (tag s = 1 ∨ (1 ≤ tag s / 7 ∧ 1 % 7 = tag s % 7)))) = true := by decide +kernel

theorem audit_sound (p : ℕ → ℕ → Bool) (t : Index) (s : ℕ)
    (ht : audit p t = true) (hs : readTag t s ≠ 0) :
    p s (readTag t s) = true := by
  induction t with
  | nil => simp [readTag] at hs
  | node k v l r left right =>
    simp only [audit, Bool.and_eq_true] at ht
    by_cases he : s = k
    · subst s
      simpa only [readTag, if_true] using ht.1
    · by_cases hl : s < k
      · simp only [readTag, if_neg he, if_pos hl] at hs ⊢
        exact left ht.2.1 hs
      · simp only [readTag, if_neg he, if_neg hl] at hs ⊢
        exact right ht.2.2 hs

theorem local_check (s : ℕ) (hs : tag s ≠ 0) :
    testNode s (tag s) = true := by
  exact audit_sound testNode certificate s checked hs

theorem propagate (s n d i : ℕ) (h : invariant s n d) (hi : i ∈ letters)
    (legal : advance s i ≠ bad) :
    invariant (advance s i) (n + i%2) (d + cost s i) := by
  have hn := local_check s h.1
  unfold testNode at hn
  simp only [Bool.and_eq_true] at hn
  have he := List.all_eq_true.mp hn.2 i hi
  simp only [testEdge, if_neg legal, decide_eq_true_eq] at he
  unfold invariant at h ⊢
  omega

theorem all_walks {s n d : ℕ} (h : Reach s n d) :
    invariant s n d := by
  induction h with
  | start s hs =>
    have h := List.all_eq_true.mp startsChecked s hs
    unfold invariant
    exact of_decide_eq_true h
  | step s n d i old hi legal ih =>
    exact propagate s n d i ih hi legal

theorem accepting_bound {s n d : ℕ} (h : Reach s n d) (ha : accepts s = true) :
    d ≤ 7 ∧ n % 7 = 0 := by
  have hw := all_walks h
  have hc := local_check s hw.1
  unfold testNode at hc
  simp only [Bool.and_eq_true] at hc
  have he := hc.1
  simp only [ha, if_true, decide_eq_true_eq] at he
  unfold invariant at hw
  omega

theorem no_terminal {s n d k pairs : ℕ} (h : Reach s n d) (ha : accepts s = true)
    (hk : 0 < k) (hn : n = 4*k) (hd : d = n - pairs)
    (cap : pairs ≤ 2*k - 1) : False := by
  have bound := accepting_bound h ha
  omega

end LastTriple

namespace LastTriple

-- The low bit of h is the most recent X bit. Each step appends the low
-- bit of its letter, keeping the whole stream for the statement only.
inductive Tape : ℕ → ℕ → ℕ → Prop where
  | start (s : ℕ) (hs : s ∈ initial) : Tape s 1 1
  | append (s t h i : ℕ) (old : Tape s t h) (hi : i ∈ letters)
      (legal : advance s i ≠ bad) :
      Tape (advance s i) (t+1) (2*h+i%2)

def population (t h : ℕ) : ℕ :=
  match t with
  | 0 => 0
  | m+1 => population m (h/2) + h%2

def pairs14 (t h : ℕ) : ℕ :=
  match t with
  | 0 => 0
  | m+1 => pairs14 m (h/2) + (h%2)*(h/16384%2)

theorem updating (s i : ℕ) (legal : advance s i ≠ bad) :
    xhist (advance s i) = (2*xhist s + i%2)%16384 := by
  obtain ⟨c,f,hist⟩ : ∃ c f, advance s i = pack ((2*xhist s + i%2)%16384) c f := by
    simp only [advance] at legal ⊢
    split_ifs at legal ⊢ <;> first | contradiction | exact ⟨_, _, rfl⟩
  rw [hist]
  simp only [xhist,pack]
  omega

theorem cost_split (s h i : ℕ) (hs : xhist s = h%16384) :
    cost s i + (i%2)*((2*h+i%2)/16384%2) = i%2 := by
  unfold cost
  have e : (2*h+i%2)/16384%2 = xhist s / 8192 := by omega
  rw [e]
  have b : xhist s / 8192 = 0 ∨ xhist s / 8192 = 1 := by omega
  rcases b with b|b <;> simp [b]

theorem tape_statistics {s t h : ℕ} (w : Tape s t h) :
    xhist s = h%16384 ∧ pairs14 t h ≤ population t h ∧
    Reach s (population t h) (population t h - pairs14 t h) := by
  induction w with
  | start s hs =>
    have hh : xhist s = 1 := by
      simp only [initial,List.mem_cons,List.not_mem_nil] at hs
      rcases hs with h|h|h|h|h <;> first | contradiction | subst s
      all_goals decide
    exact ⟨hh, by decide, Reach.start s hs⟩
  | append s t h i old hi legal ih =>
    obtain ⟨hist, bound, reach⟩ := ih
    have splitCost := cost_split s h i hist
    have div : (2*h+i%2)/2 = h := by omega
    have low : (2*h+i%2)%2 = i%2 := by omega
    simp only [population, pairs14, div, low]
    refine ⟨?_, by omega, ?_⟩
    · rw [updating s i legal, hist]
      omega
    · have rwCost :
          population t h + i%2 - (pairs14 t h + i%2*((2*h+i%2)/16384%2)) =
          population t h - pairs14 t h + cost s i := by omega
      rw [rwCost]
      exact Reach.step _ _ _ _ reach hi legal

theorem tape_bound {s t h : ℕ} (w : Tape s t h) (ha : accepts s = true) :
    population t h - pairs14 t h ≤ 7 ∧ population t h % 7 = 0 := by
  exact accepting_bound (tape_statistics w).2.2 ha

theorem no_tape {s t h k : ℕ} (w : Tape s t h) (ha : accepts s = true)
    (hk : 0 < k) (hn : population t h = 4*k) (cap : pairs14 t h ≤ 2*k - 1) :
    False := by
  exact no_terminal (tape_statistics w).2.2 ha hk hn rfl cap

end LastTriple

namespace LastTriple

set_option maxHeartbeats 32000000
set_option maxRecDepth 6000

-- A published edge is the pair consisting of the destination state key
-- and the edge reward. The headers are the fields of the public table.
structure Published where
  a : ℕ
  c : ℕ
  f : ℕ
  potential : ℕ
  residue : ℕ
  first : Bool
  last : Bool
  outgoing : List (ℕ × ℕ)

def printed : List Published := [
  ⟨12288,0,31,7,0,false,true,[]⟩,
  ⟨6144,0,31,7,0,false,false,[(2080387072,0)]⟩,
  ⟨11264,0,31,7,0,false,false,[(2080380928,0)]⟩,
  ⟨13824,0,31,7,0,false,false,[(2080386048,0)]⟩,
  ⟨6912,2048,27,7,0,false,false,[(2080388608,0)]⟩,
  ⟨3456,3072,27,7,0,false,false,[(1845500672,0)]⟩,
  ⟨1728,1536,27,7,0,false,false,[(1862274432,0)]⟩,
  ⟨864,768,27,7,0,false,false,[(1837106880,0)]⟩,
  ⟨8624,2432,19,7,0,false,false,[(1824523104,0)]⟩,
  ⟨4312,1216,19,7,0,false,false,[(1314922928,0)]⟩,
  ⟨2156,608,19,7,0,false,false,[(1294995672,0)]⟩,
  ⟨9270,304,19,7,0,false,false,[(1285032044,0)]⟩,
  ⟨12827,152,19,7,0,false,false,[(1280058422,0)]⟩,
  ⟨6413,2124,19,6,6,false,false,[(1277571611,1)]⟩,
  ⟨14605,2124,19,7,6,false,false,[(1277571611,0)]⟩,
  ⟨3206,3110,17,5,5,false,false,[(1309874445,1)]⟩,
  ⟨15494,3110,17,7,5,false,false,[(1309882637,0)]⟩,
  ⟨1603,1555,17,5,5,false,false,[(1191808134,0), (1191824518,0)]⟩,
  ⟨7747,1555,17,7,5,false,false,[(1191820422,0), (1191836806,0)]⟩,
  ⟨801,2825,1,4,4,false,false,[(1166329411,1)]⟩,
  ⟨12065,2825,17,7,4,false,false,[(1166335555,0)]⟩,
  ⟨400,3460,1,3,3,false,false,[(113394465,1)]⟩,
  ⟨14224,3460,17,7,3,false,false,[(1187147553,0)]⟩,
  ⟨200,1730,1,3,3,false,false,[(123797904,0)]⟩,
  ⟨7112,3778,17,7,3,false,false,[(1197553552,0)]⟩,
  ⟨100,865,1,3,3,false,false,[(95453384,0)]⟩,
  ⟨3556,3937,17,7,3,false,false,[(1202756552,0)]⟩,
  ⟨50,432,1,3,3,false,false,[(81281124,0)]⟩,
  ⟨1778,1968,17,7,3,false,false,[(1205358052,0)]⟩,
  ⟨25,216,1,3,3,false,false,[(74186802,0)]⟩,
  ⟨889,984,17,7,3,false,false,[(1173096178,0)]⟩,
  ⟨12,108,0,2,2,false,false,[(70647833,1)]⟩,
  ⟨8636,2540,17,7,2,false,false,[(1156973433,0)]⟩,
  ⟨6,54,0,2,2,false,false,[(1769484,0)]⟩,
  ⟨4318,1270,17,7,2,false,false,[(1182474684,0)]⟩,
  ⟨3,27,0,2,2,false,false,[(884742,0)]⟩,
  ⟨2159,635,17,7,2,false,false,[(1161662686,0)]⟩,
  ⟨1,13,0,1,1,true,false,[(442371,1)]⟩,
  ⟨9271,317,17,7,1,false,false,[(1151256687,0)]⟩,
  ⟨12827,158,17,7,0,false,false,[(1146053687,0)]⟩,
  ⟨6413,2127,17,6,6,false,false,[(1143452187,1)]⟩,
  ⟨14605,2127,17,7,6,false,false,[(1143452187,0)]⟩,
  ⟨3206,3111,17,5,5,false,false,[(1175705869,1)]⟩,
  ⟨15494,3111,17,7,5,false,false,[(1175714061,0)]⟩]

def retainedArcs (s : ℕ) : List (ℕ × ℕ) :=
  [0,2,1,3].filterMap fun i =>
    let y := advance s i
    if y = bad ∨ tag y = 1 then none else some (y, cost s i)

def testPrinted (r : Published) : Bool :=
  let s := pack r.a r.c r.f
  tag s == 7*r.potential + r.residue &&
  r.first == initial.contains s && r.last == accepts s &&
  r.outgoing == retainedArcs s

def tally (f : ℕ → ℕ → ℕ) (t : Index) : ℕ :=
  match t with
  | .nil => 0
  | .node k q l r => f k q + tally f l + tally f r

def sortedKeys (t : Index) (lo hi : ℕ) : Bool :=
  match t with
  | .nil => true
  | .node k _ l r =>
    decide (lo ≤ k ∧ k < hi) && sortedKeys l lo k && sortedKeys r (k+1) hi

def arcsFrom (s : ℕ) : ℕ :=
  (letters.filter (fun i => advance s i != bad)).length

theorem tableChecked : printed.length = 44 ∧ printed.all testPrinted = true := by decide +kernel

theorem census :
    sortedKeys certificate 0 bad = true ∧
    tally (fun _ _ => 1) certificate = 987 ∧
    tally (fun s _ => arcsFrom s) certificate = 1020 ∧
    tally (fun _ q => if q = 1 then 0 else 1) certificate = 44 ∧
    tally (fun s _ => if accepts s then 1 else 0) certificate = 1 := by decide +kernel

end LastTriple

namespace LastTriple

-- A finishing state or a valid finite extension to one.
inductive CanFinish : ℕ → Prop where
  | here (s : ℕ) (h : accepts s = true) : CanFinish s
  | more (s i : ℕ) (hi : i ∈ letters) (valid : advance s i ≠ bad)
      (rest : CanFinish (advance s i)) : CanFinish s

-- Addresses follow the same search tree as the state certificate.
def address (t : Index) (s p : ℕ) : ℕ :=
  match t with
  | .nil => 0
  | .node k _ l r =>
    if s = k then p else if s < k then address l s (2*p) else address r s (2*p+1)

def routes : Index :=
  (.node 32 4565830067963643900222665211477606271321586800594112474132518281065596462731184642597363440449640330253666537157370861152489986890446668297526493765366215390722155977559821851738652341071270453300295338381665108160
    (.node 16 6834480315243767946234693936383067272506694963913532062810317144217185936311895778180196478972242869237734896944622039309594046035864551655589147204621063634667493432691882022398556547208916910072523038543928252077070871101964480
     (.node 8 28427481329509055845196549431360468829211650146000571036659348938898126639116636249423630303740505050049986730011579225477302568372762964965384209182469190537242604972244702224590780508140462607164331985630311047989732294598328512
      (.node 4 235228230255348094681434826960771382811948742429026581324483172661320220082599500287446974183903792842169599992163532508119478835177237263306140948274703029771737169339000557824408757549311417730867714972109613346654804952261656769
       (.node 2 464505399007147093609750426048636152137843678992410872367688235906368315455847318730421298329247880172220517288311688658234525189197527592073591212325381267337284332567555473034235286198807149666460774378118978996192796456132018371
        (.node 1 759593450479657232319350306469459629957089123046848404068349057815406522629939693657683083077452218519839233926408846238027686077967761987288632247915449879726955246991039077835112204106243311954816071780863602737740600423143702534 (.node 0 758086203109182496719667402809505610404496130400358796458590965684826419697064555345197106787032548495864297595742985250962127624401230587640910722395379839222578006572205059266827358555893372970241500031374182064645109111146414080 .nil .nil) .nil)
        (.node 3 761476792527121035424588041600585168148338872031601100949502685574961141952155561907922918089673187938212867506297737520817098634265489431655765608252632977481202493284567325673991284233890270397893491706290875249684202809773457419 .nil .nil))
       (.node 6 752015016626285093960277692972558327178302183051225430381732720511766711730839197241348660283810704210685913283546994143091924645045971471904332753319569162447170784069751519909135297232613935108016878086996636440081490582464102482 (.node 5 40965251674296292168938921567318707092095655256906708050539375278462214358870529680014117404649412909221424859087644433527134157131911865906213683793526097366298405612016602920204270654343496532883050777535855202562145496478121993 .nil .nil) (.node 7 761571550711465566039917832080712255986378204804532933877049352857872923508936052601947222524761332563746372816639139572566884607133151085824020278513489602054459141022072932933037275622588449391264803791873183923174856713471787034 .nil .nil)))
      (.node 12 667123805839543312923158650449016672920477287357983795075393339138246573885639818956104890874064893087375737444293690930472788395283589342718284301394698428500088303947502932065394186162589123025215296924874993396623936533826371600
       (.node 10 418606495348626464703221522819101258254818254060987525592040590520451482484343267545886651451221729908264787461140171601236614388445155315863623770864348723335635372202433496764876558260403834993628003758825752007271976369662787787 (.node 9 43985703501408603187622901088549008202582479682530839050163262449285196485938928554559978471344591918573078881833573771266403300630475662321751983900604742796499741772448336330439900338908879829291380025150741695365002280588279943 .nil .nil) (.node 11 477632989371011493529262413545154152346179723616570086204682558107238072386146648552933155796062724516624001566236530446865636953210063910999458675129192005294459134212609375175419630510640129915490935376205434104674396967201561548 .nil .nil))
       (.node 14 755033212858054865719622837333788896524678721836393541070491928428373693777815595557671688029499175595049622419762835593090040962823744115700442576490759084425258510393660297653670791518133685275548953935829562953612995042486517787 (.node 13 752015016626991097472310322460448650976732367727606917260881348477345443681634934624728328003779622403004176685882042120087997889716441770406476834070058978901107639817914558271380724325413012021219203122127845909002175348134379545 .nil .nil) (.node 15 761698941303291299769755170071708617328727344946468265428256055697566467188474727786540128061705498941066961247016909469208706490904108672214154494816250027327692198258916147663381651308159270537845483806123732107290665973129936922 .nil .nil))))
     (.node 24 471718723357016136610284240242420295505429824322249089567940713728847346880647731953635585141542610263724706223170472762254383164629857931486477525128491361557521334456223338113753767426903351281910840466683060560246442664984117322
      (.node 20 397718446296081109943334383043872413224235749767203984011928919775788315662951201208432013976338483161088021010640400385023145557927235357337989357919068929809844707386582113024898772545827408218000012126293770061757032309219065867
       (.node 18 34154472472691274741670596509437006814176062976034787745030107440359402822667038850384559321146292201281341869564180815746762718593986524681553156991266703251341403362850046581066390814024413772159418751983441354790543166173347975 (.node 17 28433403716030590342115811061578154505160673034140540645609163871796711749786745473496990926568498569316748134843591815211848832451591673907173601630035858157018449560145186857694933596263007314287073225227802300365065715349192712 .nil .nil) (.node 19 44731929986702142363075383211849636421642202740908747397829583928173421377986890629643371219184931041422683397604498436204894504844002541679325898686663084129024027660370978004302250688513929078219488090527253594817614682736033800 .nil .nil))
       (.node 22 439749229434025952153964033401095284702546299705593112809015475582173653502465791306188986853421843099570787147479578253268985414908194627093100836333250040940075131846093046729417765535083333661564612048217409721112442915791438028 (.node 21 418630184895771561248322988694627915954889383555963756268332049992109754448450353995685357578211410990418371743282991874888759045923232333354229022711959022997317686001585212433933250440448713190765940794374979742149586583578073677 .nil .nil) (.node 23 89511239428065047429966904422437113355598050043401152341097392421615569056253059241207285335399731641921070438492576792731199924417687857509311771434828621596651213128521123869759417194785291365045239931298487287861128655560966350 .nil .nil)))
      (.node 28 752764938820296744943566248885251348016025025541808739289785539220537531083470426715952740644158057906654126077911159282606028487780157193884040956190684605016928571517867196178147454671210049515551912876780727823910560950369910938
       (.node 26 661109160001959207480941218326895066164021497109983954610656406487871620434876874770656112747920797880193809823975878945792470274782346581506598752831838843531079847958730059484000906618172557531444502571986063989343539986329370776 (.node 25 655026869043285760165043363350083300223516409370287524821591929412532383104320464258992815571322929476764001313407866630825542442007181030847948195786980377795734467206202244416298023876353323463386828995965199043085326667827249300 .nil .nil) (.node 27 752023159907757717327319500296822531534601575870089579727182729127344011120683050082695154260564553739070787808246898125488574918460202344061173703590777288426598075485185532175008346273994892319532638776323861270252869200960815134 .nil .nil))
       (.node 30 758080280723366986180945721043093755451799151469181707465737901542435572194450820080419562858377990666455064134001517108304190429670500286619241229542528772901811126901240938455931130495274016352447305242008316061985129322134896794 (.node 29 755039135243870397442206278717451057210239805667510460402374238091640279646013932797649810256786768451863763196509493834772400443477510797734259059427574281470690355164131776879099598402695993589806466358014512059229079519312740508 .nil .nil) (.node 31 763212064790986495797561872307031964388251277998934838801783765195861331992747934764461343579495498833937248857504249389367377031237689806406581736242447437489046880369552196838561688057143740944392631982691334569031309462710779931 .nil .nil)))))
    (.node 48 1703299245026848611910983898767421667161865361641499240217094013409360544385086778937840929282600093392617475085973415459424746474227951998425563902548922826031319930580045703038754705965884587319084833377454477344842
     (.node 40 1389875847795725227434110419160110543544445670727311094847768101428637152394327946191488230771504530292597540562235232196058141427668252477201018352259970744347912322968687538317598501115678909401540442454173837950985
      (.node 36 156373813222910075366928143469393964560191316060850187381750681027620788399558329146363813639283819599876054898647083462018823953160365262665131423350092467772886850945809493153685756119489077801299289034334283497479
       (.node 34 88770072737802046229913581489828265933729119053485195372865857944796129279117538122669606980771026857430366053373114571427280812817799453757155513827577138990213912379706914254597442705635714553976110621039861432456 (.node 33 24280951700951065950555760722310546575638481164800909357365723935895321394905311128133103245548067450816694143170032545763733876956334314026887502355259817151799875522649962390661825914025901894423911918735577841798 .nil .nil) (.node 35 100994701775700600929847303702486810952454038094012814132481361064792123971430507424501931035955644090095180162695026027235603234756246238711398603345673093368394975400919650125279531894982659403865296145248425017412 .nil .nil))
       (.node 38 326863732795403047566431655757010943737290633546472658745319222590068995303612804695602537484119503064222695477114116351269878644925062231803577453912619078955568260232515633280915301836446684621253803952135498891400 (.node 37 121320021002339266782751450754658677655914752753054389967888121476385386822233051491584797178035686595691640656279370289350333114618345825516639474841014097758715979126388199120641292171373370565691638948750604369993 .nil .nil) (.node 39 158898698999296817392148870598702712146955654465676125672022657183870445837578310884909499657749940907582137783791420645731912263304342213852405123152403517840278604172985775416512040246239136106388617326601615441993 .nil .nil)))
      (.node 44 1497645594336272003989990569934975770595404733703918917807495814763038912075788473894467822624643273047983551749997474045160134969191918094535831318900603201381058634800679472266079870074037105876624629610194728583243
       (.node 42 140635981024942289798910081781571915227155774334375541315587071848732634437024023411581452505136932080645580260471919335644691589655105942058612309346004428960438595389411817607167369416427148451785780054699675549773 (.node 41 1412936365780244909110218830840978127282318223532433611020782665095347517720157786005786009888083301116817254404518474017431580337936408152118055973346892132930683723778571842716677570301876999359468478014742394372298 .nil .nil) (.node 43 1487189679576791059562704375581338773874572827738250612128414428040746162107053312424433063861856519095913665633162716704732907219227739460783891511735081064679196666379077625595277983166708305618077237063816469741646 .nil .nil))
       (.node 46 1688725104888972196785933652840118271241710345160374265460895344486352372948234806507842477513472345661748564402250835336566354628477165034052081908695652265530093323668927383211686830289364943053378503997703728070670 (.node 45 1562261021561269136448576998848783457270396495617599091015896121794944534917432913941687895606876201432948540356575954692668537063883268765431233292799688148676031506706309259246866511444192742197368093002412954025994 .nil .nil) (.node 47 1653808878834917868392376949291429888509326083419295063402889068296913341413047104507009626224119295566754229321565639557294924048939006122934087950013338663995034882515964642692774830350071623917336677035903030395090 .nil .nil))))
     (.node 56 2672333142746154069249799868043700051684585865488516235662521985275206951309404164828247476611426810788048777916031008122914735040295549544370505729637560209192113902425514470746875053211394729367873651296192065175707
      (.node 52 829587539581936991661738796972558284713179082451697246898376829457963700669039731614506071003174180964148678793399090129462409621000032128819422556562317709565978872609872883232142710337234638191242388265807124758552
       (.node 50 2172100588204584155534737990141228807297730886310573023276391321954306337733544549526583786292851769309307308742339787184571685361494797559154158892527395452156984509344675752124760458682955376077439902949203893157908 (.node 49 1675375436031271012707713240311835252257606334530958882728358998223301382949221272707432816720035039912493502164136238338328208925003938578838066312449069477976566704016447106973166211473034206213231975764022546399249 .nil .nil) (.node 51 2370141951546805133508072548635560618895144245452945688645806193349628125265989034890817314919722002648491811513424505424720289886115026296730115003641969733916690694269135911698130662721980729918617127080196844814354 .nil .nil))
       (.node 54 2363442439039672363363474128839707934701631067243577325425813647904811625531374698806293311659671281738130800041831465553286792129870250817925387464106542949680753229919674338178256130813477232966935819789686771220684 (.node 53 2348715775511329535958125379750413383971427538236751713257069204872287406968222930544268553508182603926168666256425668538698191187270990647446945510513825915479447333343729119503617239750337734895396400238342210322518 .nil .nil) (.node 55 2671717706843185346240359826135438233703769035769014340424743394812606031930007986646655087032607566369144908045441152448137291499616659388555096304039290298478669508515573733682972564560200481508895805653400785256470 .nil .nil)))
      (.node 60 2685110012851153346879052614439439747873187322075088483819983008855626056531163740237543976175781624352574098846255904700094468739788998058422930078348237409341414542464550560009707768328088428874301801902071512826014
       (.node 58 2677093565734606994111445038693866695226161005944892597750388946727800821673735392122020160771989173274021124845376677463286096919745007473293567820441886472880637322859286895210658103103593143895706998551925175091228 (.node 57 2674372760439433110582369300311117422157201208765150059088983222449559910143776411019280305388303236021235198196990518918153484300971292447168618730545550169870818410715103822790343163446878646515083976928487974895773 .nil .nil) (.node 59 2682432603677128053919447453929993596734831605050374531361082565825638941423420895224433588079007771992347393299685245695235143054093159203138276543228711715498886733964078623571751996555480180674507414173966688845977 .nil .nil))
       (.node 62 2698597001302743027325865586723155960467138872656467752626990358237607663607386553186918373686993259526574317134629949341873688487603272320995049370250437632389308704466238992231385675828029653687531333791652415275163 (.node 61 2693242182952321367083602893070935856531140650906706934746770170076822511731704358634823021149013967182535092100537185798454835016830551722474432387909674262095649016949199404688755707966584677350878871690458471333921 .nil .nil) (.node 63 2711452901864905709468124965937420427358540640147356378255661903573912238798745535746289084493426179250287443522224684729020600353918970010633304373755720263216777763348492225749039698207416950206391685093844303478818 .nil .nil))))))

-- Each 48-bit record stores two ranks, two letters, and the predecessor key.
def recordAt (s : ℕ) : ℕ :=
  let k := address certificate s 1
  (readTag routes (k/16) / 2^(48*(k%16))) % 2^48

def distanceIn (s : ℕ) : ℕ := recordAt s % 64

def edgeIn (s : ℕ) : ℕ := recordAt s / 64 % 4

def distanceOut (s : ℕ) : ℕ := recordAt s / 256 % 64

def edgeOut (s : ℕ) : ℕ := recordAt s / 16384 % 4

def before (s : ℕ) : ℕ := recordAt s / 65536

def after (s : ℕ) : ℕ := advance s (edgeOut s)

def testRanks (s q : ℕ) : Bool :=
  decide (s ≠ bad ∧ q ≠ 0 ∧ tag s = q ∧
      (s ∈ initial ∨ (tag (before s) ≠ 0 ∧ distanceIn (before s) < distanceIn s ∧
        edgeIn s ∈ letters ∧ advance (before s) (edgeIn s) = s)) ∧
      (q = 1 ∨ accepts s = true ∨ (edgeOut s ∈ letters ∧ after s ≠ bad ∧
        tag (after s) ≠ 0 ∧ tag (after s) ≠ 1 ∧ distanceOut (after s) < distanceOut s)))

theorem ranksChecked : audit testRanks certificate = true := by decide +kernel

theorem exact_reachable (s : ℕ) :
    (∃ n d, Reach s n d) ↔ tag s ≠ 0 := by
  constructor
  · rintro ⟨n,d,h⟩
    exact (all_walks h).1
  · intro hs
    generalize hn : distanceIn s = n
    induction n using Nat.strong_induction_on generalizing s with
    | h n ih =>
      have tr : testRanks s (tag s) = true :=
        audit_sound testRanks certificate s ranksChecked hs
      simp only [testRanks, decide_eq_true_eq] at tr
      obtain ⟨hne, _, _, hop, _⟩ := tr
      rcases hop with hi | ⟨hp,lt,letter,next⟩
      · exact ⟨1,1,Reach.start s hi⟩
      · obtain ⟨j,w,path⟩ := ih (distanceIn (before s)) (by omega) (before s) hp rfl
        have hstep := Reach.step _ _ _ _ path letter (by rw [next]; exact hne)
        rw [next] at hstep
        exact ⟨_,_,hstep⟩

theorem viable_non_dead {s : ℕ} (h : CanFinish s) (hs : tag s ≠ 0) : tag s ≠ 1 := by
  induction h with
  | here s h =>
    have tn := local_check s hs
    simp only [testNode, Bool.and_eq_true] at tn
    have e := tn.1
    simp only [h, if_true, decide_eq_true_eq] at e
    exact e.1
  | more s i hi valid rest ih =>
    have hn := local_check s hs
    simp only [testNode, Bool.and_eq_true] at hn
    have he := List.all_eq_true.mp hn.2 i hi
    simp only [testEdge, if_neg valid, decide_eq_true_eq] at he
    exact (he.2.resolve_left (ih he.1)).1

theorem exact_viable (s : ℕ) (hs : tag s ≠ 0) :
    CanFinish s ↔ tag s ≠ 1 := by
  constructor
  · exact fun h => viable_non_dead h hs
  · intro live
    generalize hn : distanceOut s = n
    induction n using Nat.strong_induction_on generalizing s with
    | h n ih =>
      have tr : testRanks s (tag s) = true :=
        audit_sound testRanks certificate s ranksChecked hs
      simp only [testRanks, decide_eq_true_eq] at tr
      obtain ⟨_,_,_,_,h⟩ := tr
      rcases h with dead | finish | ⟨letter,valid,ht,hv,lt⟩
      · exact (live dead).elim
      · exact CanFinish.here s finish
      · exact CanFinish.more s (edgeOut s) letter valid
          (ih (distanceOut (after s)) (by omega) (after s) ht hv rfl)

end LastTriple
