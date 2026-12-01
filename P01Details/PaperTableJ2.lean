import P01Details.PaperTableJ2Rows00
import P01Details.PaperTableJ2Rows01
import P01Details.PaperTableJ2Rows02
import P01Details.PaperTableJ2Rows03
import P01Details.PaperTableJ2Rows04
import P01Details.PaperTableJ2Rows05
import P01Details.PaperTableJ2Rows06
import P01Details.PaperTableJ2Rows07
import P01Details.PaperTableJ2Rows08
import P01Details.PaperTableJ2Rows09
import P01Details.PaperTableJ2Rows10
import P01Details.PaperTableJ2Rows11
import P01Details.PaperTableJ2Rows12
import P01Details.PaperTableJ2Rows13
import P01Details.PaperTableJ2Rows14
import P01Details.PaperTableJ2Rows15

namespace Shellsort.F09.PaperTable.J2
open Shellsort.F09.Eval Shellsort.F09.Quad
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def scores (i : ℕ) := (#[23438507928,34983833674,44331491188,52093725944,58558939447,64468154109,69818541872,74727002880,79274049046,83517848899,87502029325,91260304254,94819371385,98200806198,101422346383,104498790130,107442641133,110264582388,112973831198,115578409869,118085355330,120500883724,122830521250,125079209348,127251390125,129351076381,131381909491,133347207626,135250006224,137093092164,138879032820,140610200885,142288795712,143916861732,145496304446,147028904346,148516329102,149960144262,151361822674,152722752826,154044246228,155327543983,156573822645,157784199445,158959736982,160101447431,161210296327,162287205994,163333058636,164348699155,165334937718,166292552111,167222289898,168124870427,169000986679,169851306997,170676476708,171477119632,172253839510,173007221341,173737832647,174446224650,175132933387,175798480747,176443375435,177068113864,177673180983,178259051023,178826188181,179375047229,179906074062,180419706167,180916373044,181396496550,181860491199,182308764394,182741716619,183159741577,183563226289,183952551153,184328089966,184690209923,185039271581,185375628807,185699628705,186011611528,186311910575,186600852087,186878755123,187145931448,187402685402,187649313780,187886105707,188113342516,188331297627,188540236433,188740416180,188932085862,189115486107,189290849075,189458398351,189618348843,189770906676,189916269089,190054624324,190186151515,190311020568,190429392035,190541416973,190647236799,190746983117,190840777540,190928731484,191010945935,191087511197,191158506595,191224000158,191284048243,191338695127,191387972537,191431899127,191470479886,191503705470,191531551458,191553977502,191570926388,191582322962,191588072942] : Array ℕ)[i]?.getD 0
private theorem rows (i : Fin 128) : RowCert true (1/4:ℚ) (middle i.val) (scores i.val) := by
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

theorem upper : J (1/((2/1:ℝ)^2)) ≤ (7135917/50000000:ℝ) := by
  have h := upper_of_rows (lam:=(1/4:ℚ)) (target:=(7135917/50000000:ℚ))
    (by norm_num) scores (fun i hi => rows ⟨i,hi⟩) (by decide +kernel)
  convert h using 1 <;> norm_num

end Shellsort.F09.PaperTable.J2
