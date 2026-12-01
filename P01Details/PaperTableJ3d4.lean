import P01Details.PaperTableJ3d4Rows00
import P01Details.PaperTableJ3d4Rows01
import P01Details.PaperTableJ3d4Rows02
import P01Details.PaperTableJ3d4Rows03
import P01Details.PaperTableJ3d4Rows04
import P01Details.PaperTableJ3d4Rows05
import P01Details.PaperTableJ3d4Rows06
import P01Details.PaperTableJ3d4Rows07
import P01Details.PaperTableJ3d4Rows08
import P01Details.PaperTableJ3d4Rows09
import P01Details.PaperTableJ3d4Rows10
import P01Details.PaperTableJ3d4Rows11
import P01Details.PaperTableJ3d4Rows12
import P01Details.PaperTableJ3d4Rows13
import P01Details.PaperTableJ3d4Rows14
import P01Details.PaperTableJ3d4Rows15

namespace Shellsort.F09.PaperTable.J3d4
open Shellsort.F09.Eval Shellsort.F09.Quad
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def scores (i : ℕ) := (#[38180060699,56572386764,71255565034,83212680830,93371343802,102238965254,110119118543,117209089228,123645419816,129527266027,134929391312,139909889666,144515027422,148782414830,152743160482,156423379509,159845275383,163027930870,165987896028,168739634339,171295872693,173667890242,175865771257,177898636850,179774860754,181502267125,183088304460,184540189246,185865014959,187069825135,188161652422,189147528045,190034467619,190829439834,191539324287,192170864045,192730617480,193224912837,193659807989,194041056862,194374083340,194663962807,194915411099,195132780314,195320060747,195480888105,195618555111,195736026621,195835957407,195920711835,195992384746,196052822914,196103646586,196146270662,196181925181,196211674839,196236437373,196257000654,196274038438,196288124740,196299746833,196309316926,196317182561,196323635823,196328921432,196333243823,196336773295,196339651328,196341995162,196343901707,196345450888,196346708472,196347728468,196348555137,196349224688,196349766691,196350205255,196350560006,196350846901,196351078896,196351266498,196351418221,196351540954,196351640272,196351720678,196351785811,196351838607,196351881437,196351916213,196351944480,196351967480,196351986219,196352001506,196352013995,196352024214,196352032589,196352039465,196352045121,196352049783,196352053632,196352056817,196352059458,196352061654,196352063483,196352065010,196352066288,196352067360,196352068262,196352069022,196352069664,196352070207,196352070668,196352071060,196352071394,196352071678,196352071920,196352072127,196352072303,196352072453,196352072580,196352072687,196352072776,196352072850,196352072909,196352072956,196352072990,196352073013,196352073024] : Array ℕ)[i]?.getD 0
private theorem rows (i : Fin 128) : RowCert true (16/9:ℚ) (middle i.val) (scores i.val) := by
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

theorem upper : J (1/((3/4:ℝ)^2)) ≤ (7752303/50000000:ℝ) := by
  have h := upper_of_rows (lam:=(16/9:ℚ)) (target:=(7752303/50000000:ℚ))
    (by norm_num) scores (fun i hi => rows ⟨i,hi⟩) (by decide +kernel)
  convert h using 1 <;> norm_num

end Shellsort.F09.PaperTable.J3d4
