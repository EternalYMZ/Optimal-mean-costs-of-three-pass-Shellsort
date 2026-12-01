import P01Details.PaperTableJ5Rows00
import P01Details.PaperTableJ5Rows01
import P01Details.PaperTableJ5Rows02
import P01Details.PaperTableJ5Rows03
import P01Details.PaperTableJ5Rows04
import P01Details.PaperTableJ5Rows05
import P01Details.PaperTableJ5Rows06
import P01Details.PaperTableJ5Rows07
import P01Details.PaperTableJ5Rows08
import P01Details.PaperTableJ5Rows09
import P01Details.PaperTableJ5Rows10
import P01Details.PaperTableJ5Rows11
import P01Details.PaperTableJ5Rows12
import P01Details.PaperTableJ5Rows13
import P01Details.PaperTableJ5Rows14
import P01Details.PaperTableJ5Rows15

namespace Shellsort.F09.PaperTable.J5
open Shellsort.F09.Eval Shellsort.F09.Quad
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def scores (i : ℕ) := (#[14836820113,22169560823,28127895777,33094594286,37418281577,41287701775,44816979855,48078006112,51120742577,53777350086,56451096853,58989319720,61408531632,63722046591,65940783983,68073830710,70128844524,72112350097,74029960698,75886547099,77686368288,79433174017,81130286272,82780664722,84386959832,85951556366,87476609331,88964073891,90415730460,91833205874,93217991375,94571457976,95894869647,97189394700,98456115654,99696037832,100910096872,102099165320,103264058441,104405539347,105524323557,106621083041,107696449831,108751019256,109785352833,110799980874,111795404835,112772099428,113730514543,114671076985,115594192054,116500244978,117389602226,118262612705,119119608845,119960907609,120786811403,121597608923,122393575923,123174975929,123942060893,124695071798,125434239208,126159783786,126871916764,127570840379,128256748277,128929825886,129590250754,130238192872,130873814961,131497272740,132108715177,132708284715,133296117476,133872343458,134437086701,134990465451,135532592300,136063574313,136583513146,137092505144,137590641431,138078007986,138554685709,139020750472,139476273161,139921319710,140355951115,140780223445,141194187843,141597890507,141991372671,142374670566,142747815376,143110833182,143463744888,143806566143,144139307245,144461973038,144774562787,145077070048,145369482518,145651781870,145923943576,146185936705,146437723714,146679260209,146910494690,147131368280,147341814416,147541758532,147731117700,147909800256,148077705380,148234722655,148380731582,148515601057,148639188802,148751340758,148851890414,148940658088,149017450145,149082058143,149134257912,149173808547,149200451306,149213908420] : Array ℕ)[i]?.getD 0
private theorem rows (i : Fin 128) : RowCert true (1/25:ℚ) (middle i.val) (scores i.val) := by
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

theorem upper : J (1/((5/1:ℝ)^2)) ≤ (212759/2000000:ℝ) := by
  have h := upper_of_rows (lam:=(1/25:ℚ)) (target:=(212759/2000000:ℚ))
    (by norm_num) scores (fun i hi => rows ⟨i,hi⟩) (by decide +kernel)
  convert h using 1 <;> norm_num

end Shellsort.F09.PaperTable.J5
