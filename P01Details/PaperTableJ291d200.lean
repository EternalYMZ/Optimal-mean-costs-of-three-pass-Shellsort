import P01Details.PaperTableJ291d200Rows00
import P01Details.PaperTableJ291d200Rows01
import P01Details.PaperTableJ291d200Rows02
import P01Details.PaperTableJ291d200Rows03
import P01Details.PaperTableJ291d200Rows04
import P01Details.PaperTableJ291d200Rows05
import P01Details.PaperTableJ291d200Rows06
import P01Details.PaperTableJ291d200Rows07
import P01Details.PaperTableJ291d200Rows08
import P01Details.PaperTableJ291d200Rows09
import P01Details.PaperTableJ291d200Rows10
import P01Details.PaperTableJ291d200Rows11
import P01Details.PaperTableJ291d200Rows12
import P01Details.PaperTableJ291d200Rows13
import P01Details.PaperTableJ291d200Rows14
import P01Details.PaperTableJ291d200Rows15
import P01Details.PaperTableJ291d200Rows16

namespace Shellsort.F09.PaperTable.J291d200
open Shellsort.F09.Eval Shellsort.F09.Quad
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def scores (i : ℕ) := (#[0,0,0,55959080821,64335397117,71614511125,78104093080,83987670578,89385314890,94380772630,99035273642,103395237207,107496882055,111369138139,115035567978,118515680985,121825860123,124980032266,127990164018,130866635574,133618527458,136253843772,138779688353,141202405460,143527693369,145760696990,147906084056,149968108320,151950662346,153857321898,155691383487,157455896293,159153689419,160787395291,162359469816,163872209856,165327768474,166728168342,168075313649,169371000802,170616928164,171814705007,172965859850,174071848273,175134060275,176153827209,177132428312,178071096789,178971025463,179833371934,180659263233,181449799945,182206059789,182929100655,183619963101,184279672330,184909239681,185509663665,186081930591,186627014832,187145878767,187639472476,188108733205,188554584674,188977936255,189379682079,189760700083,190121851056,190463977692,190787903686,191094432879,191384348486,191658412395,191917364568,192161922533,192392780977,192610611441,192816062114,193009757720,193192299502,193364265291,193526209659,193678664144,193822137548,193957116296,194084064852,194203426180,194315622252,194421054591,194520104844,194613135374,194700489881,194782494026,194859456074,194931667529,194999403784,195062924757,195122475525,195178286948,195230576280,195279547770,195325393242,195368292657,195408414660,195445917102,195480947540,195513643714,195544134006,195572537861,195598966195,195623521770,195646299545,195667386996,195686864412,195704805154,195721275894,195736336817,195750041787,195762438487,195773568514,195783467445,195792164856,195799684297,195806043223,195811252872,195815318081,195818237049,195820001015,195820593871] : Array ℕ)[i]?.getD 0
private theorem rows (i : Fin 129) : RowCert false (40000/84681:ℚ) (left i.val) (scores i.val) := by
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
  · exact R128.checked

theorem lower : (7492119/50000000:ℝ) ≤ J (1/((291/200:ℝ)^2)) := by
  have h := lower_of_rows (lam:=(40000/84681:ℚ)) (target:=(7492119/50000000:ℚ))
    (by norm_num) scores (fun i hi => rows ⟨i,hi⟩) (by decide +kernel)
  convert h using 1 <;> norm_num

end Shellsort.F09.PaperTable.J291d200
