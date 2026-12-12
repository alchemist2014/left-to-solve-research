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
