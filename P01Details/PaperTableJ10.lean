import P01Details.PaperTableJ10Rows00
import P01Details.PaperTableJ10Rows01
import P01Details.PaperTableJ10Rows02
import P01Details.PaperTableJ10Rows03
import P01Details.PaperTableJ10Rows04
import P01Details.PaperTableJ10Rows05
import P01Details.PaperTableJ10Rows06
import P01Details.PaperTableJ10Rows07
import P01Details.PaperTableJ10Rows08
import P01Details.PaperTableJ10Rows09
import P01Details.PaperTableJ10Rows10
import P01Details.PaperTableJ10Rows11
import P01Details.PaperTableJ10Rows12
import P01Details.PaperTableJ10Rows13
import P01Details.PaperTableJ10Rows14
import P01Details.PaperTableJ10Rows15

namespace Shellsort.F09.PaperTable.J10
open Shellsort.F09.Eval Shellsort.F09.Quad
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def scores (i : ℕ) := (#[10494246592,15686676926,19910598000,23436367016,26508942957,29262751590,31777412490,34103966798,36277695888,38324365051,40263173318,42108285941,43870954633,45561611352,47186743220,48753159243,50266777488,51730572101,52954969896,54317108677,55640283003,56927101525,58179872446,59400649541,60591269502,61753382514,62888477513,63997903201,65082885672,66144543277,67183899254,68201892503,69199386848,70177179015,71136005559,72076548884,72999442514,73905275708,74794597535,75667920465,76525723562,77368455311,78196536152,79010360737,79810299956,80596702758,81369897789,82130194876,82877886362,83613248323,84336541666,85048013134,85747896218,86436411990,87113769863,87780168290,88435795398,89080829579,89715440021,90339787203,90954023353,91558292860,92152732660,92737472595,93312635733,93878338670,94434691812,94981799625,95519760872,96048668830,96568611490,97079671738,97581927523,98075452012,98560313728,99036576678,99504300473,99963540423,100414347643,100856769124,101290847816,101716622689,102134128786,102543397273,102944455474,103337326905,103722031289,104098584573,104466998935,104827282775,105179440713,105523473562,105859378307,106187148068,106506772058,106818235530,107121519720,107416601772,107703454668,107982047133,108252343541,108514303807,108767883264,109013032540,109249697406,109477818628,109697331798,109908167143,110110249337,110303497277,110487823857,110663135711,110829332946,110986308847,111133949561,111272133752,111400732234,111519607572,111628613647,111727595193,111816387286,111894814804,111962691823,112019820982,112065992779,112100984809,112124560941,112136470408] : Array ℕ)[i]?.getD 0
private theorem rows (i : Fin 128) : RowCert true (1/100:ℚ) (middle i.val) (scores i.val) := by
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

theorem upper : J (1/((10/1:ℝ)^2)) ≤ (1580481/20000000:ℝ) := by
  have h := upper_of_rows (lam:=(1/100:ℚ)) (target:=(1580481/20000000:ℚ))
    (by norm_num) scores (fun i hi => rows ⟨i,hi⟩) (by decide +kernel)
  convert h using 1 <;> norm_num

end Shellsort.F09.PaperTable.J10
