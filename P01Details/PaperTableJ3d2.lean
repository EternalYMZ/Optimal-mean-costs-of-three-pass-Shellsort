import P01Details.PaperTableJ3d2Rows00
import P01Details.PaperTableJ3d2Rows01
import P01Details.PaperTableJ3d2Rows02
import P01Details.PaperTableJ3d2Rows03
import P01Details.PaperTableJ3d2Rows04
import P01Details.PaperTableJ3d2Rows05
import P01Details.PaperTableJ3d2Rows06
import P01Details.PaperTableJ3d2Rows07
import P01Details.PaperTableJ3d2Rows08
import P01Details.PaperTableJ3d2Rows09
import P01Details.PaperTableJ3d2Rows10
import P01Details.PaperTableJ3d2Rows11
import P01Details.PaperTableJ3d2Rows12
import P01Details.PaperTableJ3d2Rows13
import P01Details.PaperTableJ3d2Rows14
import P01Details.PaperTableJ3d2Rows15

namespace Shellsort.F09.PaperTable.J3d2
open Shellsort.F09.Eval Shellsort.F09.Quad
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def scores (i : ℕ) := (#[27050796561,40351183292,51097810076,59720628004,67299133826,74011903560,80068802029,85605717354,90716333279,95468406328,99912810439,104088904940,108027895161,111755030592,115291096143,118653455480,121856800485,124913701980,127835022550,130630231435,133307648481,135874635751,138337749908,140702864775,142975270897,145159757181,147260678415,149282011514,151227402726,153100207484,154903524245,156640223366,158312971855,159924254677,161476393170,162971561045,164411798355,165799023773,167135045483,168421570928,169660215631,170852511265,171999913125,173103807094,174165516195,175186306754,176167394222,177109948639,178015099735,178883941656,179717537285,180516922142,181283107853,182017085164,182719826514,183392288171,184035411936,184650126454,185237348144,185797981800,186332920881,186843047543,187329232446,187792334377,188233199728,188652661864,189051540410,189430640499,189790751990,190132648693,190457087620,190764808271,191056531972,191332961277,191594779447,191842649992,192077216306,192299101376,192508907572,192707216522,192894589055,193071565227,193238664411,193396385449,193545206876,193685587183,193817965139,193942760157,194060372693,194171184681,194275559999,194373844953,194466368783,194553444183,194635367829,194712420916,194784869696,194852966017,194916947854,194977039842,195033453790,195086389194,195136033727,195182563723,195226144637,195266931494,195305069308,195340693494,195373930244,195404896889,195433702230,195460446852,195485223402,195508116842,195529204676,195548557142,195566237372,195582301520,195596798848,195609771782,195621255912,195631279961,195639865692,195647027770,195652773556,195657102838,195660007488,195661471034] : Array ℕ)[i]?.getD 0
private theorem rows (i : Fin 128) : RowCert true (4/9:ℚ) (middle i.val) (scores i.val) := by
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

theorem upper : J (1/((3/2:ℝ)^2)) ≤ (14936727/100000000:ℝ) := by
  have h := upper_of_rows (lam:=(4/9:ℚ)) (target:=(14936727/100000000:ℚ))
    (by norm_num) scores (fun i hi => rows ⟨i,hi⟩) (by decide +kernel)
  convert h using 1 <;> norm_num

end Shellsort.F09.PaperTable.J3d2
