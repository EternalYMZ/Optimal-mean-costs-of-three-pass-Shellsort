import P01Details.PaperTableJ1d2Rows00
import P01Details.PaperTableJ1d2Rows01
import P01Details.PaperTableJ1d2Rows02
import P01Details.PaperTableJ1d2Rows03
import P01Details.PaperTableJ1d2Rows04
import P01Details.PaperTableJ1d2Rows05
import P01Details.PaperTableJ1d2Rows06
import P01Details.PaperTableJ1d2Rows07
import P01Details.PaperTableJ1d2Rows08
import P01Details.PaperTableJ1d2Rows09
import P01Details.PaperTableJ1d2Rows10
import P01Details.PaperTableJ1d2Rows11
import P01Details.PaperTableJ1d2Rows12
import P01Details.PaperTableJ1d2Rows13
import P01Details.PaperTableJ1d2Rows14
import P01Details.PaperTableJ1d2Rows15

namespace Shellsort.F09.PaperTable.J1d2
open Shellsort.F09.Eval Shellsort.F09.Quad
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def scores (i : ℕ) := (#[46668041156,68830597963,86336006018,100389443484,112146627105,122240916656,131052415423,138829007224,145742886440,151919575395,157454082690,162420495980,166877953706,170874514348,174449825548,177637184688,180465327470,182960037600,185145507025,187045336253,188683117513,190082625566,191267703036,192261952339,193088340549,193768800511,194323883709,194772495159,195131721195,195416747743,195640858594,195815499056,195950388967,196053669462,196132069488,196191080194,196235127806,196267738005,196291687077,196309137044,196321753557,196330806559,196337254565,196341813990,196345015245,196347247431,196348793455,196349857243,196350584560,196351078759,196351412547,196351636681,196351786339,196351885725,196351951381,196351994536,196352022763,196352041141,196352053054,196352060742,196352065685,196352068850,196352070870,196352072155,196352072969,196352073483,196352073808,196352074012,196352074140,196352074220,196352074270,196352074301,196352074321,196352074333,196352074341,196352074345,196352074348,196352074350,196352074351,196352074352,196352074352,196352074353,196352074353,196352074353,196352074353,196352074353,196352074353,196352074353,196352074353,196352074353,196352074353,196352074353,196352074353,196352074353,196352074353,196352074353,196352074353,196352074353,196352074353,196352074353,196352074353,196352074353,196352074353,196352074353,196352074353,196352074353,196352074353,196352074353,196352074353,196352074353,196352074353,196352074353,196352074353,196352074353,196352074353,196352074353,196352074353,196352074353,196352074353,196352074353,196352074353,196352074353,196352074353,196352074353,196352074353,196352074353,196352074353,196352074353] : Array ℕ)[i]?.getD 0
private theorem rows (i : Fin 128) : RowCert true (4/1:ℚ) (middle i.val) (scores i.val) := by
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

theorem upper : J (1/((1/2:ℝ)^2)) ≤ (779789/5000000:ℝ) := by
  have h := upper_of_rows (lam:=(4/1:ℚ)) (target:=(779789/5000000:ℚ))
    (by norm_num) scores (fun i hi => rows ⟨i,hi⟩) (by decide +kernel)
  convert h using 1 <;> norm_num

end Shellsort.F09.PaperTable.J1d2
