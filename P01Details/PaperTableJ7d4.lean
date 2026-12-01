import P01Details.PaperTableJ7d4Rows00
import P01Details.PaperTableJ7d4Rows01
import P01Details.PaperTableJ7d4Rows02
import P01Details.PaperTableJ7d4Rows03
import P01Details.PaperTableJ7d4Rows04
import P01Details.PaperTableJ7d4Rows05
import P01Details.PaperTableJ7d4Rows06
import P01Details.PaperTableJ7d4Rows07
import P01Details.PaperTableJ7d4Rows08
import P01Details.PaperTableJ7d4Rows09
import P01Details.PaperTableJ7d4Rows10
import P01Details.PaperTableJ7d4Rows11
import P01Details.PaperTableJ7d4Rows12
import P01Details.PaperTableJ7d4Rows13
import P01Details.PaperTableJ7d4Rows14
import P01Details.PaperTableJ7d4Rows15

namespace Shellsort.F09.PaperTable.J7d4
open Shellsort.F09.Eval Shellsort.F09.Quad
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def scores (i : ℕ) := (#[25051180277,37381742311,47356121409,55406996125,62475604429,68748935318,74420651816,79616083910,84421586784,88899579033,93096897334,97049753946,100786839686,104331353139,107702376992,110915840763,113985212189,116922005179,119736160483,122436335996,125030131606,127524265768,129924715895,132236831245,134465424611,136614847489,138689052237,140691643852,142625923438,144494924918,146301446243,148048076068,149737216669,151371103732,152951823508,154481327754,155961446776,157393900874,158780310396,160122204621,161421029608,162678155177,163894881131,165072442837,166212016254,167314722491,168381631972,169413768267,170412111634,171377602323,172311143668,173213604995,174085824357,174928611114,175742748358,176528995185,177288088812,178020746544,178727667575,179409534632,180067015450,180700764089,181311422082,181899619428,182465975428,183011099373,183535591095,184040041387,184525032304,184991137359,185438921618,185868941725,186281745838,186677873523,187057855585,187422213876,187771461064,188106100389,188426625408,188733519737,189027256795,189308299556,189577100320,189834100493,190079730391,190314409066,190538544159,190752531767,190956756349,191151590649,191337395643,191514520517,191683302660,191844067686,191997129470,192142790204,192281340477,192413059358,192538214497,192657062241,192769847752,192876805131,192978157552,193074117394,193164886368,193250655649,193331606000,193407907885,193479721575,193547197242,193610475035,193669685142,193724947825,193776373441,193824062424,193868105247,193908582344,193945563995,193979110169,194009270317,194036083115,194059576143,194079765503,194096655354,194110237373,194120490113,194127378262,194130851782] : Array ℕ)[i]?.getD 0
private theorem rows (i : Fin 128) : RowCert true (16/49:ℚ) (middle i.val) (scores i.val) := by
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

theorem upper : J (1/((7/4:ℝ)^2)) ≤ (7312837/50000000:ℝ) := by
  have h := upper_of_rows (lam:=(16/49:ℚ)) (target:=(7312837/50000000:ℚ))
    (by norm_num) scores (fun i hi => rows ⟨i,hi⟩) (by decide +kernel)
  convert h using 1 <;> norm_num

end Shellsort.F09.PaperTable.J7d4
