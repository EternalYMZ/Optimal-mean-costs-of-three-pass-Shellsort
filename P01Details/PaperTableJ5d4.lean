import P01Details.PaperTableJ5d4Rows00
import P01Details.PaperTableJ5d4Rows01
import P01Details.PaperTableJ5d4Rows02
import P01Details.PaperTableJ5d4Rows03
import P01Details.PaperTableJ5d4Rows04
import P01Details.PaperTableJ5d4Rows05
import P01Details.PaperTableJ5d4Rows06
import P01Details.PaperTableJ5d4Rows07
import P01Details.PaperTableJ5d4Rows08
import P01Details.PaperTableJ5d4Rows09
import P01Details.PaperTableJ5d4Rows10
import P01Details.PaperTableJ5d4Rows11
import P01Details.PaperTableJ5d4Rows12
import P01Details.PaperTableJ5d4Rows13
import P01Details.PaperTableJ5d4Rows14
import P01Details.PaperTableJ5d4Rows15

namespace Shellsort.F09.PaperTable.J5d4
open Shellsort.F09.Eval Shellsort.F09.Quad
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def scores (i : ℕ) := (#[29621030105,44163104299,55666833244,65227789552,73443032598,80699575257,87228363227,93179046239,98654877686,103730597549,108462371817,112893693163,117059076122,120986474819,124698923680,128215685694,131553077476,134725075760,137743772145,140619720086,143362203781,145979449435,148478793306,150866816854,153149456497,155332093512,157419628219,159416541587,161326946709,163154632075,164903098213,166575589016,168175118865,169704496489,171166346328,172563128025,173897154482,175170608795,176385560203,177543979117,178647751168,179698690183,180698549982,181649034869,182551808729,183408502692,184220721329,184990047440,185718045480,186406263751,187056235474,187669478900,188247496607,188791774143,189303778174,189784954266,190236724445,190660484638,191057602109,191429412954,191777219743,192102289347,192405850995,192689094590,192953169296,193199182409,193428198510,193641238888,193839281239,194023259603,194194064547,194352543553,194499501601,194635701932,194761866949,194878679267,194986782856,195086784286,195179254046,195264727912,195343708366,195416666031,195484041131,195546244942,195603661247,195656647762,195705537547,195750640380,195792244099,195830615894,195866003568,195898636733,195928727973,195956473941,195982056417,196005643300,196027389560,196047438132,196065920756,196082958774,196098663877,196113138798,196126477967,196138768122,196150088872,196160513226,196170108079,196178934666,196187048977,196194502139,196201340772,196207607305,196213340275,196218574586,196223341754,196227670117,196231585029,196235109020,196238261944,196241061093,196243521299,196245655003,196247472305,196248980988,196250186515,196251091999,196251698140,196252003133] : Array ℕ)[i]?.getD 0
private theorem rows (i : Fin 128) : RowCert true (16/25:ℚ) (middle i.val) (scores i.val) := by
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

theorem upper : J (1/((5/4:ℝ)^2)) ≤ (7593/50000:ℝ) := by
  have h := upper_of_rows (lam:=(16/25:ℚ)) (target:=(7593/50000:ℚ))
    (by norm_num) scores (fun i hi => rows ⟨i,hi⟩) (by decide +kernel)
  convert h using 1 <;> norm_num

end Shellsort.F09.PaperTable.J5d4
