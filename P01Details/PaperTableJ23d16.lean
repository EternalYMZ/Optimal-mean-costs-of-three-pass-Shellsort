import P01Details.PaperTableJ23d16Rows00
import P01Details.PaperTableJ23d16Rows01
import P01Details.PaperTableJ23d16Rows02
import P01Details.PaperTableJ23d16Rows03
import P01Details.PaperTableJ23d16Rows04
import P01Details.PaperTableJ23d16Rows05
import P01Details.PaperTableJ23d16Rows06
import P01Details.PaperTableJ23d16Rows07
import P01Details.PaperTableJ23d16Rows08
import P01Details.PaperTableJ23d16Rows09
import P01Details.PaperTableJ23d16Rows10
import P01Details.PaperTableJ23d16Rows11
import P01Details.PaperTableJ23d16Rows12
import P01Details.PaperTableJ23d16Rows13
import P01Details.PaperTableJ23d16Rows14
import P01Details.PaperTableJ23d16Rows15

namespace Shellsort.F09.PaperTable.J23d16
open Shellsort.F09.Eval Shellsort.F09.Quad
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def scores (i : ℕ) := (#[27630182770,41210904055,52180282518,60965989086,68689937947,75527435714,81693073864,87325823679,92521511144,97349454770,101861711144,106098562492,110091952363,113867733049,117447190361,120848110486,124085546395,127172381059,130119749663,132937361686,135633750433,138216469046,140692246396,143067112469,145346500235,147535329177,149638074364,151658823985,153601327611,155469036917,157265140217,158992591904,160654137656,162252336115,163789577641,165268100635,166690005870,168057269194,169371752931,170635216232,171849324608,173015658780,174135722989,175210952819,176242722575,177232352217,178181113843,179090237680,179960917565,180794315872,181591567873,182353785505,183082060552,183777467248,184441064320,185073896504,185676995582,186251380972,186798059943,187318027491,187812265947,188281744352,188727417671,189150225878,189551092964,189930925902,190290613608,190631025924,190953012644,191257402615,191545002910,191816598105,192072949648,192314795342,192542848935,192757799816,192960312822,193151028149,193330561355,193499503464,193658421156,193807857030,193948329945,194080335428,194204346132,194320812354,194430162586,194532804115,194629123637,194719487913,194804244425,194883722059,194958231788,195028067359,195093505983,195154809012,195212222621,195265978462,195316294321,195363374750,195407411678,195448585011,195487063208,195523003829,195556554065,195587851243,195617023304,195644189257,195669459604,195692936738,195714715320,195734882618,195753518821,195770697333,195786485020,195800942441,195814124041,195826078311,195836847917,195846469787,195854975168,195862389635,195868733057,195874019520,195878257197,195881448150,195883588085,195884666022] : Array ℕ)[i]?.getD 0
private theorem rows (i : Fin 128) : RowCert true (256/529:ℚ) (middle i.val) (scores i.val) := by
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

theorem upper : J (1/((23/16:ℝ)^2)) ≤ (3001057/20000000:ℝ) := by
  have h := upper_of_rows (lam:=(256/529:ℚ)) (target:=(3001057/20000000:ℚ))
    (by norm_num) scores (fun i hi => rows ⟨i,hi⟩) (by decide +kernel)
  convert h using 1 <;> norm_num

end Shellsort.F09.PaperTable.J23d16
