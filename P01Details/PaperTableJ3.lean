import P01Details.PaperTableJ3Rows00
import P01Details.PaperTableJ3Rows01
import P01Details.PaperTableJ3Rows02
import P01Details.PaperTableJ3Rows03
import P01Details.PaperTableJ3Rows04
import P01Details.PaperTableJ3Rows05
import P01Details.PaperTableJ3Rows06
import P01Details.PaperTableJ3Rows07
import P01Details.PaperTableJ3Rows08
import P01Details.PaperTableJ3Rows09
import P01Details.PaperTableJ3Rows10
import P01Details.PaperTableJ3Rows11
import P01Details.PaperTableJ3Rows12
import P01Details.PaperTableJ3Rows13
import P01Details.PaperTableJ3Rows14
import P01Details.PaperTableJ3Rows15

namespace Shellsort.F09.PaperTable.J3
open Shellsort.F09.Eval Shellsort.F09.Quad
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def scores (i : ℕ) := (#[19146588503,28595850613,36261285852,42640900107,48184063414,52941735210,57396007859,61496300748,65307844866,68877717929,72241189035,75425481554,78452127145,81338504334,84098881497,86745146010,89287327593,91733982590,94092481785,96369229786,98569834831,100699242075,102761839497,104761543015,106701865577,108585973777,110416734635,112196754555,113928412006,115613885110,117255175082,118854126259,120412443303,121931706050,123413382388,124858839477,126269353559,127646118574,128990253749,130302810306,131584777425,132837087530,134060621023,135256210512,136424644602,137566671313,138683001150,139774309884,140841241070,141884408325,142904397404,143901768089,144877055908,145830773712,146763413110,147675445790,148567324725,149439485289,150292346270,151126310816,151941767299,152739090112,153518640404,154280766765,155025805847,155754082951,156465912559,157161598834,157841436077,158505709152,159154693878,159788657395,160407858497,161012547942,161602968739,162179356414,162741939245,163290938494,163826568602,164349037380,164858546178,165355290033,165839457812,166311232326,166770790447,167218303188,167653935794,168077847797,168490193072,168891119873,169280770857,169659283091,170026788052,170383411610,170729273989,171064489729,171389167620,171703410629,172007315804,172300974171,172584470607,172857883700,173121285589,173374741783,173618310968,173852044785,174075987588,174290176185,174494639543,174689398481,174874465320,175049843514,175215527247,175371500990,175517739027,175654204937,175780851035,175897617765,176004433036,176101211513,176187853837,176264245780,176330257331,176385741694,176430534203,176464451137,176487288423,176498820225] : Array ℕ)[i]?.getD 0
private theorem rows (i : Fin 128) : RowCert true (1/9:ℚ) (middle i.val) (scores i.val) := by
  fin_cases i
  · exact R000.checked
  · exact R001.checked
  · exact R002.checked
  · exact R003.checked
  · exact R004.checked
  · exact R005.checked
  · exact R006.checked
  · exact R007.checked
  · exact R008.checked
  · exact R009.checked
  · exact R010.checked
  · exact R011.checked
  · exact R012.checked
  · exact R013.checked
  · exact R014.checked
  · exact R015.checked
  · exact R016.checked
  · exact R017.checked
  · exact R018.checked
  · exact R019.checked
  · exact R020.checked
  · exact R021.checked
  · exact R022.checked
  · exact R023.checked
  · exact R024.checked
  · exact R025.checked
  · exact R026.checked
  · exact R027.checked
  · exact R028.checked
  · exact R029.checked
  · exact R030.checked
  · exact R031.checked
  · exact R032.checked
  · exact R033.checked
  · exact R034.checked
  · exact R035.checked
  · exact R036.checked
  · exact R037.checked
  · exact R038.checked
  · exact R039.checked
  · exact R040.checked
  · exact R041.checked
  · exact R042.checked
  · exact R043.checked
  · exact R044.checked
  · exact R045.checked
  · exact R046.checked
  · exact R047.checked
  · exact R048.checked
  · exact R049.checked
  · exact R050.checked
  · exact R051.checked
  · exact R052.checked
  · exact R053.checked
  · exact R054.checked
  · exact R055.checked
  · exact R056.checked
  · exact R057.checked
  · exact R058.checked
  · exact R059.checked
  · exact R060.checked
  · exact R061.checked
  · exact R062.checked
  · exact R063.checked
  · exact R064.checked
  · exact R065.checked
  · exact R066.checked
  · exact R067.checked
  · exact R068.checked
  · exact R069.checked
  · exact R070.checked
  · exact R071.checked
  · exact R072.checked
  · exact R073.checked
  · exact R074.checked
  · exact R075.checked
  · exact R076.checked
  · exact R077.checked
  · exact R078.checked
  · exact R079.checked
  · exact R080.checked
  · exact R081.checked
  · exact R082.checked
  · exact R083.checked
  · exact R084.checked
  · exact R085.checked
  · exact R086.checked
  · exact R087.checked
  · exact R088.checked
  · exact R089.checked
  · exact R090.checked
  · exact R091.checked
  · exact R092.checked
  · exact R093.checked
  · exact R094.checked
  · exact R095.checked
  · exact R096.checked
  · exact R097.checked
  · exact R098.checked
  · exact R099.checked
  · exact R100.checked
  · exact R101.checked
  · exact R102.checked
  · exact R103.checked
  · exact R104.checked
  · exact R105.checked
  · exact R106.checked
  · exact R107.checked
  · exact R108.checked
  · exact R109.checked
  · exact R110.checked
  · exact R111.checked
  · exact R112.checked
  · exact R113.checked
  · exact R114.checked
  · exact R115.checked
  · exact R116.checked
  · exact R117.checked
  · exact R118.checked
  · exact R119.checked
  · exact R120.checked
  · exact R121.checked
  · exact R122.checked
  · exact R123.checked
  · exact R124.checked
  · exact R125.checked
  · exact R126.checked
  · exact R127.checked

theorem upper : J (1/((3/1:ℝ)^2)) ≤ (12808079/100000000:ℝ) := by
  have h := upper_of_rows (lam:=(1/9:ℚ)) (target:=(12808079/100000000:ℚ))
    (by norm_num) scores (fun i hi => rows ⟨i,hi⟩) (by decide +kernel)
  convert h using 1 <;> norm_num

end Shellsort.F09.PaperTable.J3
