import P01Details.PaperTableJ11d8Rows00
import P01Details.PaperTableJ11d8Rows01
import P01Details.PaperTableJ11d8Rows02
import P01Details.PaperTableJ11d8Rows03
import P01Details.PaperTableJ11d8Rows04
import P01Details.PaperTableJ11d8Rows05
import P01Details.PaperTableJ11d8Rows06
import P01Details.PaperTableJ11d8Rows07
import P01Details.PaperTableJ11d8Rows08
import P01Details.PaperTableJ11d8Rows09
import P01Details.PaperTableJ11d8Rows10
import P01Details.PaperTableJ11d8Rows11
import P01Details.PaperTableJ11d8Rows12
import P01Details.PaperTableJ11d8Rows13
import P01Details.PaperTableJ11d8Rows14
import P01Details.PaperTableJ11d8Rows15

namespace Shellsort.F09.PaperTable.J11d8
open Shellsort.F09.Eval Shellsort.F09.Quad
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def scores (i : ℕ) := (#[28248636682,42128595328,53137677410,62292568689,70170530650,77139782077,83419974821,89153382533,94438126862,99345201003,103927930178,108227587116,112276908093,116102393059,119725866296,123165568462,126436941142,129553203449,132525784295,135364652174,138078570676,140675299211,143161752667,145544129819,147828017666,150018476974,152120112992,154137134331,156073402312,157932472551,159717630185,161431919863,163078171410,164659021928,166176934996,167634217492,169033034549,170375423010,171663303723,172898492917,174082712841,175217601780,176304723495,177345576104,178341600389,179294187468,180204685801,181074407471,181904633706,182696619620,183451598169,184170783329,184855372539,185506548446,186125480015,186713323071,187271220352,187800301142,188301680565,188776458610,189225718967,189650527725,190051931996,190430958514,190788612259,191125875130,191443704702,191743033100,192024765986,192289781689,192538930484,192773034008,192992884832,193199246179,193392851774,193574405837,193744583196,193904029520,194053361653,194193168049,194324009293,194446418697,194560902961,194667942887,194767994149,194861488092,194948832559,195030412751,195106592089,195177713091,195244098250,195306050907,195363856117,195417781506,195468078107,195514981179,195558711007,195599473675,195637461815,195672855329,195705822080,195736518556,195765090506,195791673538,195816393697,195839368003,195860704963,195880505049,195898861151,195915858993,195931577526,195946089281,195959460706,195971752457,195983019679,195993312236,196002674927,196011147667,196018765631,196025559373,196031554907,196036773759,196041232968,196044945065,196047917991,196050154979,196051654380,196052409425] : Array ℕ)[i]?.getD 0
private theorem rows (i : Fin 128) : RowCert true (64/121:ℚ) (middle i.val) (scores i.val) := by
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

theorem upper : J (1/((11/8:ℝ)^2)) ≤ (15069717/100000000:ℝ) := by
  have h := upper_of_rows (lam:=(64/121:ℚ)) (target:=(15069717/100000000:ℚ))
    (by norm_num) scores (fun i hi => rows ⟨i,hi⟩) (by decide +kernel)
  convert h using 1 <;> norm_num

end Shellsort.F09.PaperTable.J11d8
