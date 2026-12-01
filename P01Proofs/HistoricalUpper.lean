import P01Proofs.HistoricalRows00
import P01Proofs.HistoricalRows01
import P01Proofs.HistoricalRows02
import P01Proofs.HistoricalRows03
import P01Proofs.HistoricalRows04
import P01Proofs.HistoricalRows05
import P01Proofs.HistoricalRows06
import P01Proofs.HistoricalRows07
import P01Proofs.HistoricalRows08
import P01Proofs.HistoricalRows09
import P01Proofs.HistoricalRows10
import P01Proofs.HistoricalRows11
import P01Proofs.HistoricalRows12
import P01Proofs.HistoricalRows13
import P01Proofs.HistoricalRows14
import P01Proofs.HistoricalRows15

namespace Shellsort.F09.Historical
open Shellsort.F09.Eval Shellsort.F09.Quad
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def scores (i : ℕ) := (#[33097607150,49309873082,62039306039,72603414626,81643112796,89593620673,96714904808,103175606495,109092219715,114549172383,119609991819,124323936034,128730148237,132860376306,136740819103,140393419214,143836792243,147086910215,150157614152,153061005179,155807747332,158407304916,160868130465,163197814970,165403209157,167490522754,169465407366,171333027567,173098123831,174765069928,176337926395,177820490813,179216344859,180528897656,181761424671,182917101473,183999031775,185010269490,185953834822,186832724682,187649917975,188408376441,189111041855,189760830385,190360624915,190913266064,191421542542,191888181395,192315838571,192707090167,193064424589,193390235793,193686817726,193956359976,194200944647,194422544405,194623021636,194804128605,194967508550,195114697570,195247127215,195366127672,195472931424,195568677302,195654414828,195731108758,195799643761,195860829159,195915403667,195964040085,196007349898,196045887749,196080155749,196110607620,196137652626,196161659309,196182959005,196201849139,196218596304,196233439127,196246590917,196258242113,196268562536,196277703452,196285799457,196292970199,196299321941,196304948974,196309934906,196314353815,196318271293,196321745382,196324827418,196327562782,196329991573,196332149210,196334066971,196335772464,196337290058,196338641255,196339845026,196340918109,196341875267,196342729525,196343492368,196344173931,196344783150,196345327906,196345815150,196346251011,196346640890,196346989547,196347301172,196347579452,196347827625,196348048532,196348244658,196348418168,196348570940,196348704595,196348820515,196348919864,196349003603,196349072504,196349127155,196349167965,196349195170,196349208824] : Array ℕ)[i]?.getD 0
private theorem rows (i : Fin 128) : RowCert true 1 (middle i.val) (scores i.val) := by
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

theorem J_one_upper : J 1 ≤ (15371270:ℝ)/100000000 := by
  have result := upper_of_rows (lam:=(1:ℚ)) (target:=(15371270/100000000:ℚ))
    (by norm_num) scores (fun i hi => rows ⟨i,hi⟩) (by decide +kernel)
  convert result using 1 <;> norm_num

end Shellsort.F09.Historical
