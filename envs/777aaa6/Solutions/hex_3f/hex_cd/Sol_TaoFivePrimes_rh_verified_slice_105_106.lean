-- Prove2me | solution 1 for TaoFivePrimes.rh_verified_slice_105_106
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-01T03:43:39.732435+00:00
-- url     : https://prove2.me/submissions/a977c515-6f0d-4e60-a357-b3408e9b2ef8

import Theorems.hex_11.hex_33.Thm_TaoFivePrimes_rh14to100_moments_enclosed
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.LSeries.HurwitzZetaEven
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic
import Mathlib.Tactic.GCongr
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1024
namespace RH1000Analytic
namespace CertifiedTaylorQuadrature
end CertifiedTaylorQuadrature
end RH1000Analytic
namespace CertifiedTaylorQuadrature
end CertifiedTaylorQuadrature
namespace CertifiedPackedConvolution
end CertifiedPackedConvolution
namespace RH106Proof
namespace CertifiedLocalPolynomial
noncomputable def bivariatePowerValue (m n : ℕ)
    (a : Fin (m+1) → Fin (n+1) → ℚ) (x y : ℝ) : ℝ :=
  ∑ i : Fin (m+1), ∑ j : Fin (n+1), (a i j:ℝ)*x^(i:ℕ)*y^(j:ℕ)
end CertifiedLocalPolynomial
namespace RH106Numerical
open CertifiedLocalPolynomial Complex Finset
noncomputable def roundedNumerators : List ℤ := [4033988397, 72614060488, -56265857887, -13631584038, 19781941696, -4345029406, -654966908, 419557367, -50537588, -6331152, 2378275, -179411, -22774, 5447, -261, -39, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def rounded (n : ℕ) : ℤ := roundedNumerators.getD n 0
noncomputable def powerMatrix : List (List ℚ) := [
  [(1762574679806191:ℚ)/1638400000000, (-13300059642591:ℚ)/409600000000, (-754790949431091:ℚ)/409600000000, (53585647982409:ℚ)/51200000000, (109156292011:ℚ)/20480000000, (-3651537505953:ℚ)/25600000000, (942714683869:ℚ)/25600000000, (956789141:ℚ)/1600000000, (-11408824971:ℚ)/6400000000, (17808743:ℚ)/64000000, (12527471:ℚ)/1600000000, (-1469199:ℚ)/200000000, (303173:ℚ)/400000000, (2961:ℚ)/100000000, (-261:ℚ)/20000000, (3:ℚ)/3125000],
  [(251596983143697:ℚ)/1638400000000, (-53585647982409:ℚ)/204800000000, (-109156292011:ℚ)/40960000000, (1217179168651:ℚ)/10240000000, (-942714683869:ℚ)/20480000000, (-6697523987:ℚ)/6400000000, (26620591599:ℚ)/6400000000, (-53426229:ℚ)/64000000, (-37582413:ℚ)/1280000000, (5387063:ℚ)/160000000, (-3334903:ℚ)/800000000, (-38493:ℚ)/200000000, (7917:ℚ)/80000000, (-21:ℚ)/2500000, 0, 0],
  [(109156292011:ℚ)/1638400000000, (-3651537505953:ℚ)/409600000000, (2828144051607:ℚ)/409600000000, (6697523987:ℚ)/25600000000, (-79861774797:ℚ)/51200000000, (1121950809:ℚ)/2560000000, (263076891:ℚ)/12800000000, (-48483567:ℚ)/1600000000, (30014127:ℚ)/6400000000, (423423:ℚ)/1600000000, (-261261:ℚ)/1600000000, (819:ℚ)/50000000, 0, 0, 0, 0],
  [(-134673526267:ℚ)/1638400000000, (-956789141:ℚ)/102400000000, (11408824971:ℚ)/102400000000, (-53426229:ℚ)/1024000000, (-37582413:ℚ)/10240000000, (48483567:ℚ)/6400000000, (-10004709:ℚ)/6400000000, (-181467:ℚ)/1600000000, (111969:ℚ)/1280000000, (-429:ℚ)/40000000, 0, 0, 0, 0, 0, 0],
  [(-1267647219:ℚ)/1638400000000, (17808743:ℚ)/16384000000, (12527471:ℚ)/81920000000, (-5387063:ℚ)/10240000000, (3334903:ℚ)/20480000000, (423423:ℚ)/25600000000, (-87087:ℚ)/5120000000, (429:ℚ)/160000000, 0, 0, 0, 0, 0, 0, 0, 0],
  [(-1138861:ℚ)/1638400000000, (1469199:ℚ)/204800000000, (-909519:ℚ)/204800000000, (-38493:ℚ)/51200000000, (23751:ℚ)/20480000000, (-819:ℚ)/3200000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [(23321:ℚ)/1638400000000, (2961:ℚ)/409600000000, (-1827:ℚ)/81920000000, (21:ℚ)/2560000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [(87:ℚ)/1638400000000, (-3:ℚ)/51200000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
noncomputable def rowMatrix : List (List ℚ) := [
  [(1762574679806191:ℚ)/1638400000000, (8795139986174167:ℚ)/8192000000000, (12087091616129373:ℚ)/11468800000000, (759595868966934137:ℚ)/745472000000000, (2171640396201943763:ℚ)/2236416000000000, (641330389453617943:ℚ)/702873600000000, (6931923878656162423:ℚ)/8200192000000000, (739728092994866143:ℚ)/958464000000000, (7313789281402970941:ℚ)/10543104000000000, (1005098909922593011:ℚ)/1640038400000000, (124364594858428037:ℚ)/234291200000000, (334711970423642793:ℚ)/745472000000000, (39256519967152247:ℚ)/106496000000000, (16672034633029193:ℚ)/57344000000000, (1771267375732559:ℚ)/8192000000000, (47767256271627:ℚ)/327680000000],
  [(251596983143697:ℚ)/1638400000000, (1115089854432061:ℚ)/8192000000000, (20411724404377937:ℚ)/172032000000000, (75604262994326823:ℚ)/745472000000000, (189309474264397477:ℚ)/2236416000000000, (30655021080890377:ℚ)/447283200000000, (12473706398113159:ℚ)/234291200000000, (27333678698193997:ℚ)/702873600000000, (3595578958352729:ℚ)/140574720000000, (21937530403020289:ℚ)/1640038400000000, (11446171146471283:ℚ)/4920115200000000, (-1299303853364663:ℚ)/172032000000000, (-932553466322797:ℚ)/57344000000000, (-585448175128297:ℚ)/24576000000000, (-743798235896441:ℚ)/24576000000000, (-58390305077023:ℚ)/1638400000000],
  [(109156292011:ℚ)/1638400000000, (-4322935214549:ℚ)/8192000000000, (-1730591556817:ℚ)/1638400000000, (-32342897345233:ℚ)/21299200000000, (-203936724016317:ℚ)/106496000000000, (-526507904227527:ℚ)/234291200000000, (-2949390649349523:ℚ)/1171456000000000, (-3197498801673199:ℚ)/1171456000000000, (-3381152559080471:ℚ)/1171456000000000, (-701025409152463:ℚ)/234291200000000, (-714907058523887:ℚ)/234291200000000, (-326790319967237:ℚ)/106496000000000, (-324636502920269:ℚ)/106496000000000, (-24537333976797:ℚ)/8192000000000, (-4774092178857:ℚ)/1638400000000, (-4601401089117:ℚ)/1638400000000],
  [(-134673526267:ℚ)/1638400000000, (-2035411520261:ℚ)/24576000000000, (-14172499826083:ℚ)/172032000000000, (-60381985813213:ℚ)/745472000000000, (-25170755218673:ℚ)/319488000000000, (-33930663111899:ℚ)/447283200000000, (-53926101107181:ℚ)/745472000000000, (-4366278044989:ℚ)/63897600000000, (-20430692385073:ℚ)/319488000000000, (-44195310562157:ℚ)/745472000000000, (-24347654224219:ℚ)/447283200000000, (-22131751119083:ℚ)/447283200000000, (-33171687005917:ℚ)/745472000000000, (-972036611333:ℚ)/24576000000000, (-852838395781:ℚ)/24576000000000, (-49145591547:ℚ)/1638400000000],
  [(-1267647219:ℚ)/1638400000000, (-3446766797:ℚ)/4915200000000, (-863361347:ℚ)/1376256000000, (-82464942193:ℚ)/149094400000000, (-214526744539:ℚ)/447283200000000, (-12159744617:ℚ)/29818880000000, (-50451437613:ℚ)/149094400000000, (-17385144589:ℚ)/63897600000000, (-892012059:ℚ)/4259840000000, (-4495848993:ℚ)/29818880000000, (-43164011903:ℚ)/447283200000000, (-20933486051:ℚ)/447283200000000, (-266201497:ℚ)/149094400000000, (1324972973:ℚ)/34406400000000, (121436793:ℚ)/1638400000000, (172262853:ℚ)/1638400000000],
  [(-1138861:ℚ)/1638400000000, (-1776441:ℚ)/8192000000000, (12564577:ℚ)/57344000000000, (7008821:ℚ)/11468800000000, (10991493:ℚ)/11468800000000, (159065407:ℚ)/126156800000000, (958274123:ℚ)/630784000000000, (156307461:ℚ)/90112000000000, (6880349:ℚ)/3604480000000, (257873503:ℚ)/126156800000000, (270330351:ℚ)/126156800000000, (126604873:ℚ)/57344000000000, (128565337:ℚ)/57344000000000, (25786269:ℚ)/11468800000000, (3653579:ℚ)/1638400000000, (717511:ℚ)/327680000000],
  [(23321:ℚ)/1638400000000, (120553:ℚ)/8192000000000, (122761:ℚ)/8192000000000, (1603897:ℚ)/106496000000000, (1593121:ℚ)/106496000000000, (313097:ℚ)/21299200000000, (1522909:ℚ)/106496000000000, (1467313:ℚ)/106496000000000, (1400617:ℚ)/106496000000000, (1324741:ℚ)/106496000000000, (248321:ℚ)/21299200000000, (1153129:ℚ)/106496000000000, (1061233:ℚ)/106496000000000, (74449:ℚ)/8192000000000, (67297:ℚ)/8192000000000, (2413:ℚ)/327680000000],
  [(87:ℚ)/1638400000000, (403:ℚ)/8192000000000, (371:ℚ)/8192000000000, (339:ℚ)/8192000000000, (307:ℚ)/8192000000000, (11:ℚ)/327680000000, (243:ℚ)/8192000000000, (211:ℚ)/8192000000000, (179:ℚ)/8192000000000, (147:ℚ)/8192000000000, (23:ℚ)/1638400000000, (83:ℚ)/8192000000000, (51:ℚ)/8192000000000, (19:ℚ)/8192000000000, (-13:ℚ)/8192000000000, (-9:ℚ)/1638400000000]]
noncomputable def bernsteinMatrix : List (List ℚ) := [
  [(1762574679806191:ℚ)/1638400000000, (8795139986174167:ℚ)/8192000000000, (12087091616129373:ℚ)/11468800000000, (759595868966934137:ℚ)/745472000000000, (2171640396201943763:ℚ)/2236416000000000, (641330389453617943:ℚ)/702873600000000, (6931923878656162423:ℚ)/8200192000000000, (739728092994866143:ℚ)/958464000000000, (7313789281402970941:ℚ)/10543104000000000, (1005098909922593011:ℚ)/1640038400000000, (124364594858428037:ℚ)/234291200000000, (334711970423642793:ℚ)/745472000000000, (39256519967152247:ℚ)/106496000000000, (16672034633029193:ℚ)/57344000000000, (1771267375732559:ℚ)/8192000000000, (47767256271627:ℚ)/327680000000],
  [(6294809870893517:ℚ)/5734400000000, (6268106975765123:ℚ)/5734400000000, (644778172048981051:ℚ)/602112000000000, (2696387672881432891:ℚ)/2609152000000000, (2565132041279667303:ℚ)/2609152000000000, (5293732385852845559:ℚ)/5740134400000000, (3497146205323364109:ℚ)/4100096000000000, (28684534170538801483:ℚ)/36900864000000000, (25733096695848625631:ℚ)/36900864000000000, (3528814949930585683:ℚ)/5740134400000000, (9146520807667696361:ℚ)/17220403200000000, (3506030214401379017:ℚ)/7827456000000000, (955723141664131871:ℚ)/2609152000000000, (24715327861979641:ℚ)/86016000000000, (18226408327243649:ℚ)/86016000000000, (806731832214961:ℚ)/5734400000000],
  [(9630939832771051:ℚ)/8601600000000, (47846038975258831:ℚ)/43008000000000, (327476874449462861:ℚ)/301056000000000, (820200341243224733:ℚ)/782745600000000, (3894668541218571769:ℚ)/3913728000000000, (8023978497919318703:ℚ)/8610201600000000, (1763919453105211043:ℚ)/2050048000000000, (2063195750898053333:ℚ)/2635776000000000, (12931429588974116131:ℚ)/18450432000000000, (5308448778232126931:ℚ)/8610201600000000, (1524956953089349733:ℚ)/2870067200000000, (582740162205770563:ℚ)/1304576000000000, (284784840463888013:ℚ)/782745600000000, (1743595364816221:ℚ)/6144000000000, (8921286989424143:ℚ)/43008000000000, (77676977949493:ℚ)/573440000000],
  [(8183059956038241:ℚ)/7168000000000, (121700232819748973:ℚ)/107520000000000, (831372028933304359:ℚ)/752640000000000, (494896410173863717:ℚ)/465920000000000, (757937177208901441:ℚ)/752640000000000, (20266045915905648377:ℚ)/21525504000000000, (31132776219016960123:ℚ)/35875840000000000, (7270019640704109931:ℚ)/9225216000000000, (4640621876772204901:ℚ)/6589440000000000, (22176807302707804231:ℚ)/35875840000000000, (11438042090350025237:ℚ)/21525504000000000, (124489175002586531:ℚ)/279552000000000, (1178075502091267471:ℚ)/3261440000000000, (30116220602781269:ℚ)/107520000000000, (21808398895207753:ℚ)/107520000000000, (932544890042781:ℚ)/7168000000000],
  [(4170162816078653:ℚ)/3584000000000, (20630359226622077:ℚ)/17920000000000, (422005229218834313:ℚ)/376320000000000, (1755398669961902243:ℚ)/1630720000000000, (712054203451184903:ℚ)/698880000000000, (10234874277406857059:ℚ)/10762752000000000, (15696256085182040301:ℚ)/17937920000000000, (332619045350309689:ℚ)/419328000000000, (16316811906074447399:ℚ)/23063040000000000, (11114922347095577237:ℚ)/17937920000000000, (5717856149374626251:ℚ)/10762752000000000, (2226786486264407:ℚ)/5017600000000, (584532890464057707:ℚ)/1630720000000000, (34654600862806747:ℚ)/125440000000000, (1521317735492233:ℚ)/7680000000000, (89315666562497:ℚ)/716800000000],
  [(60696879078523:ℚ)/51200000000, (6293030316104437:ℚ)/5376000000000, (14276761268368041:ℚ)/12544000000000, (76222739512126111:ℚ)/69888000000000, (72024112105188011:ℚ)/69888000000000, (206710070065636561:ℚ)/215255040000000, (4747158516582238633:ℚ)/5381376000000000, (368198252279445839:ℚ)/461260800000000, (1638815058615991727:ℚ)/2306304000000000, (1113879383813382103:ℚ)/1793792000000000, (571507708941932393:ℚ)/1076275200000000, (216293746421791601:ℚ)/489216000000000, (173935528799697109:ℚ)/489216000000000, (209114047211087:ℚ)/768000000000, (1038662977030841:ℚ)/5376000000000, (127918717759411:ℚ)/1075200000000],
  [(216368874057257:ℚ)/179200000000, (3198383120364631:ℚ)/2688000000000, (21728896747979357:ℚ)/18816000000000, (90076467026626131:ℚ)/81536000000000, (3399003805885651:ℚ)/3261440000000, (173914782233599333:ℚ)/179379200000000, (797458371461970877:ℚ)/896896000000000, (132304277868151349:ℚ)/164736000000000, (822807503151956851:ℚ)/1153152000000000, (557999375682267021:ℚ)/896896000000000, (285533352029181439:ℚ)/538137600000000, (107700777431440913:ℚ)/244608000000000, (28739614734752403:ℚ)/81536000000000, (5045629492113901:ℚ)/18816000000000, (101163633695227:ℚ)/537600000000, (2898011328591:ℚ)/25600000000],
  [(3147101370239:ℚ)/2560000000, (77384552254829:ℚ)/64000000000, (524797151440463:ℚ)/448000000000, (1303136463610133:ℚ)/1164800000000, (18410077605614263:ℚ)/17472000000000, (5373979971763717:ℚ)/5491200000000, (57400483739675777:ℚ)/64064000000000, (5118697973683057:ℚ)/6336000000000, (59002741640102033:ℚ)/82368000000000, (5703302393300227:ℚ)/9152000000000, (162988832909011:ℚ)/307507200000, (589105532449927:ℚ)/1344000000000, (2034115764439037:ℚ)/5824000000000, (70931070963469:ℚ)/268800000000, (11712347778073:ℚ)/64000000000, (1373403167679:ℚ)/12800000000]]
noncomputable def entry (m : List (List ℚ)) (i j : ℕ) : ℚ := (m.getD i []).getD j 0
noncomputable def a (i : Fin 8) (j : Fin 16) : ℚ := entry powerMatrix i j
noncomputable def c (n : ℕ) : ℝ := (rounded n:ℝ)/(10^8:ℝ)
noncomputable def realValue (x y : ℝ) : ℝ :=
  (4033988397:ℝ)/100000000*x^0*y^0 +
  (9076757561:ℝ)/12500000*x^0*y^1 +
  (-56265857887:ℝ)/100000000*x^0*y^2 +
  (56265857887:ℝ)/100000000*x^2*y^0 +
  (-6815792019:ℝ)/50000000*x^0*y^3 +
  (20447376057:ℝ)/50000000*x^2*y^1 +
  (309092839:ℝ)/1562500*x^0*y^4 +
  (-927278517:ℝ)/781250*x^2*y^2 +
  (309092839:ℝ)/1562500*x^4*y^0 +
  (-2172514703:ℝ)/50000000*x^0*y^5 +
  (2172514703:ℝ)/5000000*x^2*y^3 +
  (-2172514703:ℝ)/10000000*x^4*y^1 +
  (-163741727:ℝ)/25000000*x^0*y^6 +
  (491225181:ℝ)/5000000*x^2*y^4 +
  (-491225181:ℝ)/5000000*x^4*y^2 +
  (163741727:ℝ)/25000000*x^6*y^0 +
  (419557367:ℝ)/100000000*x^0*y^7 +
  (-8810704707:ℝ)/100000000*x^2*y^5 +
  (2936901569:ℝ)/20000000*x^4*y^3 +
  (-2936901569:ℝ)/100000000*x^6*y^1 +
  (-12634397:ℝ)/25000000*x^0*y^8 +
  (88440779:ℝ)/6250000*x^2*y^6 +
  (-88440779:ℝ)/2500000*x^4*y^4 +
  (88440779:ℝ)/6250000*x^6*y^2 +
  (-12634397:ℝ)/25000000*x^8*y^0 +
  (-395697:ℝ)/6250000*x^0*y^9 +
  (3561273:ℝ)/1562500*x^2*y^7 +
  (-24928911:ℝ)/3125000*x^4*y^5 +
  (8309637:ℝ)/1562500*x^6*y^3 +
  (-3561273:ℝ)/6250000*x^8*y^1 +
  (95131:ℝ)/4000000*x^0*y^10 +
  (-856179:ℝ)/800000*x^2*y^8 +
  (1997751:ℝ)/400000*x^4*y^6 +
  (-1997751:ℝ)/400000*x^6*y^4 +
  (856179:ℝ)/800000*x^8*y^2 +
  (-95131:ℝ)/4000000*x^10*y^0 +
  (-179411:ℝ)/100000000*x^0*y^11 +
  (1973521:ℝ)/20000000*x^2*y^9 +
  (-5920563:ℝ)/10000000*x^4*y^7 +
  (41443941:ℝ)/50000000*x^6*y^5 +
  (-5920563:ℝ)/20000000*x^8*y^3 +
  (1973521:ℝ)/100000000*x^10*y^1 +
  (-11387:ℝ)/50000000*x^0*y^12 +
  (375771:ℝ)/25000000*x^2*y^10 +
  (-1127313:ℝ)/10000000*x^4*y^8 +
  (2630397:ℝ)/12500000*x^6*y^6 +
  (-1127313:ℝ)/10000000*x^8*y^4 +
  (375771:ℝ)/25000000*x^10*y^2 +
  (-11387:ℝ)/50000000*x^12*y^0 +
  (5447:ℝ)/100000000*x^0*y^13 +
  (-212433:ℝ)/50000000*x^2*y^11 +
  (778921:ℝ)/20000000*x^4*y^9 +
  (-2336763:ℝ)/25000000*x^6*y^7 +
  (7010289:ℝ)/100000000*x^8*y^5 +
  (-778921:ℝ)/50000000*x^10*y^3 +
  (70811:ℝ)/100000000*x^12*y^1 +
  (-261:ℝ)/100000000*x^0*y^14 +
  (23751:ℝ)/100000000*x^2*y^12 +
  (-261261:ℝ)/100000000*x^4*y^10 +
  (783783:ℝ)/100000000*x^6*y^8 +
  (-783783:ℝ)/100000000*x^8*y^6 +
  (261261:ℝ)/100000000*x^10*y^4 +
  (-23751:ℝ)/100000000*x^12*y^2 +
  (261:ℝ)/100000000*x^14*y^0 +
  (-39:ℝ)/100000000*x^0*y^15 +
  (819:ℝ)/20000000*x^2*y^13 +
  (-10647:ℝ)/20000000*x^4*y^11 +
  (39039:ℝ)/20000000*x^6*y^9 +
  (-50193:ℝ)/20000000*x^8*y^7 +
  (117117:ℝ)/100000000*x^10*y^5 +
  (-3549:ℝ)/20000000*x^12*y^3 +
  (117:ℝ)/20000000*x^14*y^1 +
  (3:ℝ)/50000000*x^0*y^16 +
  (-9:ℝ)/1250000*x^2*y^14 +
  (273:ℝ)/2500000*x^4*y^12 +
  (-3003:ℝ)/6250000*x^6*y^10 +
  (3861:ℝ)/5000000*x^8*y^8 +
  (-3003:ℝ)/6250000*x^10*y^6 +
  (273:ℝ)/2500000*x^12*y^4 +
  (-9:ℝ)/1250000*x^14*y^2 +
  (3:ℝ)/50000000*x^16*y^0
lemma complex_identity (x y : ℝ) :
    (∑ n ∈ Finset.range 40, (c n:ℂ)*((y:ℂ)-Complex.I*x)^n)-(realValue x y:ℂ)=
      Complex.I*(-x*RH106Proof.CertifiedLocalPolynomial.bivariatePowerValue 7 15 a
        (4*x^2) (y+1/2):ℂ) := by
  norm_num [c,rounded,roundedNumerators,Finset.sum_range_succ,realValue,
    RH106Proof.CertifiedLocalPolynomial.bivariatePowerValue,a,entry,powerMatrix,Fin.sum_univ_succ]
  push_cast
  ring_nf
  norm_num [Complex.I_pow_eq_pow_mod]
  try simp only [Complex.I_sq,Complex.I_pow_three,pow_zero,pow_one]
  apply Complex.ext <;> simp [←Complex.ofReal_pow,Complex.mul_re,Complex.mul_im] <;> ring
end RH106Numerical
end RH106Proof

/- Moment functions and proposed rounded values from sometik179's
height-14–100 certificate, c9908072-d99a-4431-aad8-a72c6352619a.
Original theta/Mellin attribution: Gabewhigham. No enclosure is asserted here.
-/
namespace RH106Proof

set_option autoImplicit false
set_option maxHeartbeats 0
set_option Elab.async true
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
open Real MeasureTheory Set


/- Exact integer translation of the accepted proposed Mellin moments.
Original analytic method and moments: sometik179; theta/Mellin: Gabewhigham.
The finite validity fields are ordinary Lean kernel proofs. This data alone
asserts no analytic coefficient enclosure or RH theorem. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
namespace RHLocalTranslationArithmetic
open Finset
noncomputable def denominator : ℕ := 8*10^64*2^4096
noncomputable def chooseFast (k n : ℕ) : ℕ :=
  if n ≤ k then k.factorial/(n.factorial*(k-n).factorial) else 0
noncomputable def numerator (p : ℤ) (S n : ℕ) : ℤ :=
  (if n=0 then (4*10^64*2^4096:ℤ) else 0)*(S:ℤ)-
  (S:ℤ)*∑ j ∈ range 256,
    TaoFivePrimes_RH14To100RoundedMomentData.getD j 0*(-1:ℤ)^j*
    ((2^(4096-16*j+n):ℕ):ℤ)*
    ((chooseFast (2*j+2) n:ℤ)*p^(2*j+2-n)+
      (chooseFast (2*j) n:ℤ)*p^(2*j-n))
noncomputable def Valid (p : ℤ) (S N : ℕ) (cs : List ℤ) : Prop :=
  ∀ n : Fin N, |(10^8:ℤ)*numerator p S n-cs.getD n 0*(denominator:ℤ)| ≤ (denominator:ℤ)
noncomputable instance (p : ℤ) (S N : ℕ) (cs : List ℤ) : Decidable (Valid p S N cs) :=
  inferInstanceAs (Decidable (∀ n : Fin N, _ ≤ _))
end RHLocalTranslationArithmetic
noncomputable def TaoFivePrimes_RH101To102TranslationCertificate : { cs : List ℤ // RHLocalTranslationArithmetic.Valid 203 (10^33) 32 cs } :=
  ⟨[4866968715, 22013961324, -25022939073, 5053576357, 2992204322, -1551557643, 160404139, 53205217, -16609352, 915159, 315029, -62270, 1777, 773, -104, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], by decide +kernel⟩


open Complex MeasureTheory Set Finset HurwitzZeta
open scoped BigOperators

namespace RH1000Analytic
namespace ZetaSix
noncomputable def P : WeakFEPair ℂ := hurwitzEvenFEPair 0
end ZetaSix
namespace TaoZetaWide
noncomputable def maj (t : ℝ) : ℝ :=
  if t ≤ 1 then 21/10*(t^(-14:ℝ)*Real.exp (-Real.pi/t))
  else 21/10*(t^(12:ℝ)*Real.exp (-Real.pi*t))
noncomputable def gInd : ℝ → ℝ :=
  Set.indicator (Ioi 1) fun u => u^(12:ℝ)*Real.exp (-Real.pi*u)
end TaoZetaWide
namespace CertifiedTaylorQuadrature
noncomputable def coefficient (f : ℂ → ℂ) (c : ℂ) (n : ℕ) : ℂ :=
  iteratedDeriv n f c/(n.factorial:ℂ)
lemma coefficient_bound (f : ℂ → ℂ) (hf : Differentiable ℂ f) (c : ℂ)
    (R M : ℝ) (hR : 0< R) (hb : ∀ z ∈ Metric.sphere c R, ‖f z‖≤ M) (n : ℕ) :
    ‖coefficient f c n‖ ≤  M/R^n := by
  have hd := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR
    hf.diffContOnCl hb
  rw [coefficient, norm_div, Complex.norm_natCast]
  have hn : (0:ℝ)< n.factorial := by positivity
  apply (div_le_iff₀ hn).mpr
  calc
    ‖iteratedDeriv n f c‖ ≤  n.factorial*M/R^n := hd
    _ = M/R^n*n.factorial := by ring
end CertifiedTaylorQuadrature
namespace CertifiedComplexTaylor
open RH1000Analytic.CertifiedTaylorQuadrature
noncomputable def polynomial (f : ℂ → ℂ) (c : ℂ) (N : ℕ) (z : ℂ) : ℂ :=
  ∑ n ∈ range N, coefficient f c n*(z-c)^n
noncomputable def remainder (f : ℂ → ℂ) (c : ℂ) (N : ℕ) (z : ℂ) : ℂ :=
  f z-polynomial f c N z
end CertifiedComplexTaylor
namespace CertifiedLocalXi
noncomputable def xi (s : ℂ) : ℂ :=
  1/2+s*(s-1)/2*completedRiemannZeta₀ s
noncomputable def center (T : ℝ) : ℂ := 1/2+(T:ℂ)*I
end CertifiedLocalXi
end RH1000Analytic

noncomputable def TaoFivePrimes_RH105To106TranslationCertificate : { cs : List ℤ // RHLocalTranslationArithmetic.Valid 211 (10^35) 40 cs } :=
  ⟨[4033988397, 72614060488, -56265857887, -13631584038, 19781941696, -4345029406, -654966908, 419557367, -50537588, -6331152, 2378275, -179411, -22774, 5447, -261, -39, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], by decide +kernel⟩

noncomputable def _root_.TaoFivePrimes_RH105To106RoundedCoefficients : List ℤ := [4033988397, 72614060488, -56265857887, -13631584038, 19781941696, -4345029406, -654966908, 419557367, -50537588, -6331152, 2378275, -179411, -22774, 5447, -261, -39, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]



section Height100Module3

set_option autoImplicit false
open Complex Finset
open scoped BigOperators

namespace CertifiedMomentConvolution
open RH1000Analytic.CertifiedTaylorQuadrature

end CertifiedMomentConvolution

end Height100Module3

section Height100Module4

open Complex Finset
namespace CertifiedExponentialJets
open RH1000Analytic.CertifiedTaylorQuadrature CertifiedMomentConvolution

end CertifiedExponentialJets

end Height100Module4

section Height100Module5

open Complex Finset
namespace CertifiedIntegerExponentialJets
open CertifiedMomentConvolution CertifiedExponentialJets

end CertifiedIntegerExponentialJets

end Height100Module5

section Height100Module6

set_option autoImplicit false
open Finset
open scoped BigOperators
namespace CertifiedSignedODEConvolution
open CertifiedIntegerExponentialJets

end CertifiedSignedODEConvolution

end Height100Module6

section Height100Module7

set_option autoImplicit false
namespace CertifiedListODEVectors
open CertifiedSignedODEConvolution
open Finset
open scoped BigOperators

end CertifiedListODEVectors

end Height100Module7

section Height100Module8

set_option autoImplicit false
open Finset
namespace CertifiedPackedHorner
open CertifiedPackedConvolution

end CertifiedPackedHorner

namespace CertifiedPackedHorner

end CertifiedPackedHorner

end Height100Module8

section Height100Module9

open Complex MeasureTheory Set HurwitzZeta Real
open scoped Real

namespace ZetaSix

/-- The Jacobi-theta functional-equation pair underlying Mathlib's completed zeta function. -/
noncomputable def P : WeakFEPair ℂ := hurwitzEvenFEPair 0

lemma evenKernel_zero_eq_F_int {t : ℝ} (ht : 0 < t) :
    evenKernel 0 t = HurwitzKernelBounds.F_int 0 0 t := by
  have h := (hasSum_int_evenKernel 0 ht).tsum_eq
  have h2 : HurwitzKernelBounds.F_int 0 ((0 : ℝ) : UnitAddCircle) t
      = ∑' n : ℤ, HurwitzKernelBounds.f_int 0 0 t n := by
    simp only [HurwitzKernelBounds.F_int, Function.Periodic.lift_coe]
  simp only [QuotientAddGroup.mk_zero] at h2 h
  rw [h2, ← h]
  simp [HurwitzKernelBounds.f_int]

/-- Explicit bound for the theta kernel: `|θ t - 1| ≤  2 e ^ (-π t) / (1 - e ^ (-π t))`. -/
lemma abs_evenKernel_zero_sub_one_le {t : ℝ} (ht : 0 < t) :
    |evenKernel 0 t - 1| ≤  2 * rexp (-π * t) / (1 - rexp (-π * t)) := by
  have h1 := HurwitzKernelBounds.F_nat_zero_zero_sub_le ht
  have h2 := HurwitzKernelBounds.F_nat_zero_le (a := 1) zero_le_one ht
  have h3 : HurwitzKernelBounds.F_int 0 ((0 : ℝ) : UnitAddCircle) t
      = HurwitzKernelBounds.F_nat 0 0 t + HurwitzKernelBounds.F_nat 0 (1 - 0) t :=
    HurwitzKernelBounds.F_int_eq_of_mem_Icc 0 (by simp) ht
  simp only [QuotientAddGroup.mk_zero, sub_zero] at h3
  simp only [Real.norm_eq_abs, one_pow, mul_one] at h1 h2
  rw [evenKernel_zero_eq_F_int ht, h3,
    show HurwitzKernelBounds.F_nat 0 0 t + HurwitzKernelBounds.F_nat 0 1 t - 1
      = (HurwitzKernelBounds.F_nat 0 0 t - 1) + HurwitzKernelBounds.F_nat 0 1 t from by ring]
  calc |_| ≤  |HurwitzKernelBounds.F_nat 0 0 t - 1| + |HurwitzKernelBounds.F_nat 0 1 t| :=
        abs_add_le _ _
    _ ≤  rexp (-π * t) / (1 - rexp (-π * t)) + rexp (-π * t) / (1 - rexp (-π * t)) :=
        add_le_add h1 h2
    _ = 2 * rexp (-π * t) / (1 - rexp (-π * t)) := by ring
/-- The theta functional equation in the form we need. -/
lemma evenKernel_eq_of_pos {t : ℝ} (h0 : 0 < t) :
    evenKernel 0 t = t ^ (-(1 : ℝ) / 2) * evenKernel 0 (1 / t) := by
  have h := evenKernel_functional_equation 0 t
  rw [← evenKernel_eq_cosKernel_of_zero] at h
  rw [h]
  congr 1
  rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_mul h0.le]
  norm_num

lemma f_modif_of_one_lt {t : ℝ} (ht : 1 < t) :
    P.f_modif t = ((evenKernel 0 t : ℝ) : ℂ) - 1 := by
  simp [P, WeakFEPair.f_modif, hurwitzEvenFEPair, ht, not_lt.2 ht.le, Set.indicator_of_notMem]

lemma f_modif_of_lt_one {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    P.f_modif t = ((evenKernel 0 t : ℝ) : ℂ) - ((t ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) := by
  simp [P, WeakFEPair.f_modif, hurwitzEvenFEPair, h0, h1, not_lt.2 h1.le]
  norm_num

lemma f_modif_one : P.f_modif 1 = 0 := by
  simp [P, WeakFEPair.f_modif]

lemma exp_pi_ge_23 : (23 : ℝ) ≤  rexp π := by
  have h1 : (0.7853 : ℝ) < π / 4 := by nlinarith [Real.pi_gt_d4]
  have hp : (0 : ℝ) < π / 4 := by positivity
  have h2 : (2.19 : ℝ) ≤  rexp (π / 4) := by
    have h := Real.sum_le_exp_of_nonneg (x := π / 4) hp.le 6
    simp [Finset.sum_range_succ, Nat.factorial] at h
    nlinarith [h1, pow_pos hp 2, pow_pos hp 3, pow_pos hp 4, pow_pos hp 5]
  have h3 : (rexp (π / 4)) ^ 4 = rexp π := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h4 : (2.19 : ℝ) ^ 4 ≤  (rexp (π / 4)) ^ 4 := by gcongr
  rw [← h3]; nlinarith [h4]

lemma exp_neg_pi_le_23 : rexp (-π) ≤  1 / 23 := by
  have h := exp_pi_ge_23
  have hprod : rexp (-π) * rexp π = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos (-π), Real.exp_pos π]

lemma abs_evenKernel_sub_one_le_of_one_le {t : ℝ} (ht : 1 ≤  t) :
    |evenKernel 0 t - 1| ≤  21 / 10 * rexp (-π * t) := by
  have hexp : rexp (-π * t) ≤  rexp (-π) := by
    apply Real.exp_le_exp.2
    nlinarith [Real.pi_pos]
  have h23 : rexp (-π * t) ≤  1 / 23 := le_trans hexp exp_neg_pi_le_23
  have hpos : 0 < rexp (-π * t) := Real.exp_pos _
  have hd : (0 : ℝ) < 1 - rexp (-π * t) := by linarith
  refine (abs_evenKernel_zero_sub_one_le (by linarith)).trans ?_
  rw [div_le_iff₀ hd]
  nlinarith

lemma norm_f_modif_le_of_one_lt {t : ℝ} (ht : 1 < t) :
    ‖P.f_modif t‖ ≤  21 / 10 * rexp (-π * t) := by
  rw [f_modif_of_one_lt ht,
    show ((evenKernel 0 t : ℝ) : ℂ) - 1 = ((evenKernel 0 t - 1 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs]
  exact abs_evenKernel_sub_one_le_of_one_le ht.le

lemma norm_f_modif_le_of_lt_one {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    ‖P.f_modif t‖ ≤  21 / 10 * t ^ (-(1 : ℝ) / 2) * rexp (-π / t) := by
  have ht1 : (1 : ℝ) ≤  1 / t := by rw [le_div_iff₀ h0]; linarith
  have hrpow : (0 : ℝ) < t ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos h0 _
  rw [f_modif_of_lt_one h0 h1,
    show ((evenKernel 0 t : ℝ) : ℂ) - ((t ^ (-(1 : ℝ) / 2) : ℝ) : ℂ)
      = ((evenKernel 0 t - t ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs, evenKernel_eq_of_pos h0,
    show t ^ (-(1 : ℝ) / 2) * evenKernel 0 (1 / t) - t ^ (-(1 : ℝ) / 2)
      = t ^ (-(1 : ℝ) / 2) * (evenKernel 0 (1 / t) - 1) from by ring,
    abs_mul, abs_of_pos hrpow, mul_comm (21 / 10 : ℝ), mul_assoc]
  have h := abs_evenKernel_sub_one_le_of_one_le ht1
  rw [show -π * (1 / t) = -π / t by ring] at h
  exact mul_le_mul_of_nonneg_left h hrpow.le

/-- `∫_0^∞ x^k e^{-π x} dx = k! / π^{k+1}`. -/
lemma integral_pow_mul_exp (k : ℕ) :
    (∫ x in Set.Ioi (0 : ℝ), x ^ k * rexp (-π * x)) = (Nat.factorial k) / π ^ (k + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (k : ℝ) + 1) (r := π) (by positivity)
    Real.pi_pos
  have hc : (∫ x in Set.Ioi (0 : ℝ), x ^ ((k : ℝ) + 1 - 1) * rexp (-(π * x)))
      = ∫ x in Set.Ioi (0 : ℝ), x ^ k * rexp (-π * x) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    have hx0 : (0 : ℝ) < x := hx
    rw [show ((k : ℝ) + 1 - 1) = (k : ℝ) by ring, Real.rpow_natCast]
    ring_nf
  rw [hc, Real.Gamma_nat_eq_factorial k,
    show ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast] at h
  rw [h, div_pow, one_pow]
  field_simp

lemma integrableOn_pow_mul_exp (k : ℕ) :
    IntegrableOn (fun x : ℝ => x ^ k * rexp (-π * x)) (Set.Ioi 0) := by
  have hg : IntegrableOn (fun y : ℝ => rexp (-y) * y ^ ((k : ℝ) + 1 - 1)) (Set.Ioi 0) :=
    Real.GammaIntegral_convergent (by positivity)
  have hs := (integrableOn_Ioi_comp_mul_left_iff
    (fun y : ℝ => rexp (-y) * y ^ ((k : ℝ) + 1 - 1)) 0 Real.pi_pos).mpr (by simpa using hg)
  have hc : IntegrableOn
      (fun x : ℝ => (π ^ k)⁻¹ * (rexp (-(π * x)) * (π * x) ^ ((k : ℝ) + 1 - 1))) (Set.Ioi 0) :=
    hs.const_mul _
  refine hc.congr_fun (fun x hx => ?_) measurableSet_Ioi
  have hx0 : (0 : ℝ) < x := hx
  rw [show ((k : ℝ) + 1 - 1) = (k : ℝ) by ring, Real.mul_rpow Real.pi_pos.le hx0.le,
    Real.rpow_natCast, Real.rpow_natCast]
  have hne : (π : ℝ) ^ k ≠ 0 := by positivity
  field_simp

end ZetaSix

end Height100Module9

section Height100Module10

open Real MeasureTheory Set HurwitzZeta HurwitzKernelBounds

namespace TaoZetaBounds

end TaoZetaBounds

end Height100Module10

section Height100Module11

open Real MeasureTheory Set Filter
open scoped Topology

namespace TaoZetaBounds

end TaoZetaBounds

end Height100Module11

section Height100Module12

open Real MeasureTheory Set Filter Finset HurwitzZeta HurwitzKernelBounds

namespace CertifiedZetaQuadrature
open _root_.CertifiedZetaQuadrature
open TaoZetaBounds

end CertifiedZetaQuadrature

end Height100Module12

section Height100Module13

open Complex Finset Metric

namespace CertifiedZetaQuadrature
open _root_.CertifiedZetaQuadrature

end CertifiedZetaQuadrature

end Height100Module13

section Height100Module14

open Real MeasureTheory Set Filter HurwitzZeta
namespace CertifiedZetaQuadrature
open _root_.CertifiedZetaQuadrature

end CertifiedZetaQuadrature

end Height100Module14

section Height100Module15

open Complex MeasureTheory Metric Set Finset
namespace CertifiedZetaQuadrature
open _root_.CertifiedZetaQuadrature

end CertifiedZetaQuadrature

end Height100Module15

section Height100Module16

open Real MeasureTheory Set Filter Finset
namespace CertifiedZetaQuadrature
open _root_.CertifiedZetaQuadrature

end CertifiedZetaQuadrature

end Height100Module16

section Height100Module17

open Complex MeasureTheory Set HurwitzZeta Real
open scoped Real
set_option autoImplicit false
set_option exponentiation.threshold 1024
set_option maxRecDepth 10000

namespace TaoZetaWide256
open ZetaSix

noncomputable def maj (t : ℝ) : ℝ :=
  if t ≤  1 then 21 / 10 * (t ^ (-130 : ℝ) * rexp (-π / t))
  else 21 / 10 * (t ^ (128 : ℝ) * rexp (-π * t))

lemma integrableOn_outer :
    IntegrableOn (fun t : ℝ => t ^ (128 : ℝ) * rexp (-π * t)) (Set.Ioi 1) := by
  simpa only [Real.rpow_ofNat] using
    (ZetaSix.integrableOn_pow_mul_exp 128).mono_set (Ioi_subset_Ioi zero_le_one)

lemma outer_le :
    (∫ t in Set.Ioi (1 : ℝ), t ^ (128 : ℝ) * rexp (-π * t)) ≤  ((10^152) : ℝ) / (21 / 10) := by
  have h := MeasureTheory.setIntegral_mono_set
    (ZetaSix.integrableOn_pow_mul_exp 128)
    (Filter.Eventually.of_forall (fun x : ℝ => by positivity :
      ∀ x : ℝ, 0 ≤  x ^ 128 * rexp (-π * x)))
    (Filter.Eventually.of_forall (Ioi_subset_Ioi (show (0 : ℝ) ≤  1 by norm_num)))
  simp only [Real.rpow_ofNat] at *
  rw [ZetaSix.integral_pow_mul_exp] at h
  have hp : (157/50 : ℝ) ^ 129 ≤ π ^ 129 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.pi_gt_d2] : (157/50:ℝ)≤π) 129
  have hpi : (0 : ℝ) < π ^ 129 := by positivity
  have hb : (Nat.factorial 128 : ℝ) / π ^ 129 ≤  (10^152) / (21 / 10) := by
    rw [div_le_iff₀ hpi]
    norm_num [Nat.factorial] at *
    nlinarith
  exact h.trans hb

/-- The kernel of the substituted integral: `u^{-1/2} e^{-π u}` cut off below `1`. -/
private noncomputable def gInd : ℝ → ℝ :=
  Set.indicator (Set.Ioi 1) fun u => u ^ (128 : ℝ) * rexp (-π * u)

private lemma gInd_integrableOn : IntegrableOn gInd (Set.Ioi (0 : ℝ)) := by
  rw [gInd]
  exact (integrableOn_outer.integrable_indicator measurableSet_Ioi).integrableOn

private lemma integral_gInd : (∫ y in Set.Ioi (0 : ℝ), gInd y)
    = ∫ u in Set.Ioi (1 : ℝ), u ^ (128 : ℝ) * rexp (-π * u) := by
  rw [gInd, MeasureTheory.integral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, Set.Ioi_inter_Ioi]
  norm_num

private lemma cov_ptwise (x : ℝ) (hx : x ∈ Set.Ioi (0 : ℝ)) :
    (|(-1 : ℝ)| * x ^ ((-1 : ℝ) - 1)) • gInd (x ^ (-1 : ℝ))
      = (Set.Ioo (0 : ℝ) 1).indicator (fun x => x ^ (-130 : ℝ) * rexp (-π / x)) x := by
  have hx0 : 0 < x := hx
  have hinv : x ^ (-1 : ℝ) = x⁻¹ := by rw [Real.rpow_neg_one]
  rcases lt_or_ge x 1 with h | h
  · have h1 : (1 : ℝ) < x⁻¹ := by rw [lt_inv_comm₀ (by norm_num) hx0]; simpa using h
    rw [Set.indicator_of_mem (show x ∈ Set.Ioo (0 : ℝ) 1 from ⟨hx0, h⟩), gInd, hinv,
      Set.indicator_of_mem (Set.mem_Ioi.mpr h1)]
    have hd : -π * x⁻¹ = -π / x := by field_simp
    have hpow : (x⁻¹) ^ (128 : ℝ) = x ^ (-128 : ℝ) := by
      rw [← Real.rpow_neg_one x, ← Real.rpow_mul hx0.le]
      norm_num
    rw [hd, hpow, smul_eq_mul]
    have hxx : x ^ ((-1 : ℝ) - 1) * x ^ (-128 : ℝ) = x ^ (-130 : ℝ) := by
      rw [← Real.rpow_add hx0]
      norm_num
    rw [show |(-1 : ℝ)| = 1 by norm_num, one_mul, ← mul_assoc, hxx]
  · have h1 : x⁻¹ ≤  1 := by rw [inv_le_one_iff₀]; right; exact h
    rw [Set.indicator_of_notMem (by simp; intro _; exact h), gInd, hinv,
      Set.indicator_of_notMem (by simp [not_lt.2 h1])]
    simp

lemma integrableOn_inner :
    IntegrableOn (fun x : ℝ => x ^ (-130 : ℝ) * rexp (-π / x)) (Set.Ioc (0 : ℝ) 1) := by
  have h1 : IntegrableOn
      (fun x : ℝ => (|(-1 : ℝ)| * x ^ ((-1 : ℝ) - 1)) • gInd (x ^ (-1 : ℝ))) (Set.Ioi 0) :=
    (MeasureTheory.integrableOn_Ioi_comp_rpow_iff gInd (by norm_num : (-1 : ℝ) ≠ 0)).mpr
      gInd_integrableOn
  have h2 : IntegrableOn
      ((Set.Ioo (0 : ℝ) 1).indicator fun x => x ^ (-130 : ℝ) * rexp (-π / x)) (Set.Ioi 0) :=
    h1.congr_fun cov_ptwise measurableSet_Ioi
  have h3 := (MeasureTheory.integrable_indicator_iff measurableSet_Ioo).mp h2
  rw [IntegrableOn, Measure.restrict_restrict measurableSet_Ioo,
    show Set.Ioo (0 : ℝ) 1 ∩ Set.Ioi 0 = Set.Ioo (0 : ℝ) 1 by
      ext x; simp only [mem_inter_iff, Set.mem_Ioo, Set.mem_Ioi]; tauto] at h3
  rw [IntegrableOn, ← MeasureTheory.Measure.restrict_congr_set
    (Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := 1))]
  exact h3

lemma integral_inner : (∫ x in Set.Ioc (0 : ℝ) 1, x ^ (-130 : ℝ) * rexp (-π / x))
    = ∫ u in Set.Ioi (1 : ℝ), u ^ (128 : ℝ) * rexp (-π * u) := by
  have hcov := MeasureTheory.integral_comp_rpow_Ioi gInd (by norm_num : (-1 : ℝ) ≠ 0)
  rw [integral_gInd] at hcov
  rw [setIntegral_congr_fun measurableSet_Ioi cov_ptwise] at hcov
  rw [MeasureTheory.integral_indicator measurableSet_Ioo, Measure.restrict_restrict
    measurableSet_Ioo, show Set.Ioo (0 : ℝ) 1 ∩ Set.Ioi 0 = Set.Ioo (0 : ℝ) 1 by
      ext x; simp only [mem_inter_iff, Set.mem_Ioo, Set.mem_Ioi]; tauto] at hcov
  rw [← MeasureTheory.Measure.restrict_congr_set (Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := 1))]
  exact hcov

lemma integrableOn_maj_Ioc : IntegrableOn maj (Set.Ioc (0 : ℝ) 1) := by
  have h : IntegrableOn (fun x : ℝ => 21 / 10 * (x ^ (-130 : ℝ) * rexp (-π / x)))
      (Set.Ioc (0 : ℝ) 1) := integrableOn_inner.const_mul (21 / 10)
  refine h.congr_fun ?_ measurableSet_Ioc
  intro t ht
  simp [maj, ht.2]

lemma integrableOn_maj_Ioi : IntegrableOn maj (Set.Ioi (1 : ℝ)) := by
  have h : IntegrableOn (fun t : ℝ => 21 / 10 * (t ^ (128 : ℝ) * rexp (-π * t)))
      (Set.Ioi (1 : ℝ)) := integrableOn_outer.const_mul (21 / 10)
  refine h.congr_fun ?_ measurableSet_Ioi
  intro t ht
  simp [maj, not_le.2 (Set.mem_Ioi.mp ht)]

lemma integrableOn_maj : IntegrableOn maj (Set.Ioi 0) := by
  rw [show Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 from (Ioc_union_Ioi_eq_Ioi zero_le_one).symm]
  exact integrableOn_maj_Ioc.union integrableOn_maj_Ioi

lemma integral_maj_le : ∫ t in Set.Ioi (0 : ℝ), maj t ≤  (2*10^152) := by
  have hsplit : ∫ t in Set.Ioi (0 : ℝ), maj t
      = (∫ t in Set.Ioc (0 : ℝ) 1, maj t) + ∫ t in Set.Ioi (1 : ℝ), maj t := by
    rw [show Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 from (Ioc_union_Ioi_eq_Ioi zero_le_one).symm]
    exact setIntegral_union (by simp [Set.disjoint_left]) measurableSet_Ioi
      integrableOn_maj_Ioc integrableOn_maj_Ioi
  have h1 : ∫ t in Set.Ioc (0 : ℝ) 1, maj t
      = 21 / 10 * ∫ u in Set.Ioi (1 : ℝ), u ^ (128 : ℝ) * rexp (-π * u) := by
    rw [setIntegral_congr_fun measurableSet_Ioc
      (g := fun t : ℝ => 21 / 10 * (t ^ (-130 : ℝ) * rexp (-π / t)))
      (fun t ht => by simp [maj, ht.2]), integral_const_mul, integral_inner]
  have h2 : ∫ t in Set.Ioi (1 : ℝ), maj t
      = 21 / 10 * ∫ u in Set.Ioi (1 : ℝ), u ^ (128 : ℝ) * rexp (-π * u) := by
    rw [setIntegral_congr_fun measurableSet_Ioi
      (g := fun t : ℝ => 21 / 10 * (t ^ (128 : ℝ) * rexp (-π * t)))
      (fun t ht => by simp [maj, not_le.2 (Set.mem_Ioi.mp ht)]), integral_const_mul]
  rw [hsplit, h1, h2]
  have hJ := outer_le
  linarith

lemma norm_integrand_le {s : ℂ} (h0 : -256 ≤  s.re) (h1 : s.re ≤  257) {t : ℝ} (ht : 0 < t) :
    ‖(t : ℂ) ^ (s / 2 - 1) • P.f_modif t‖ ≤  maj t := by
  rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht,
    show (s / 2 - 1).re = s.re / 2 - 1 by simp]
  rcases lt_trichotomy t 1 with hlt | rfl | hgt
  · have hmaj : maj t = 21 / 10 * (t ^ (-130 : ℝ) * rexp (-π / t)) := by simp [maj, hlt.le]
    rw [hmaj]
    have hstep : t ^ (s.re / 2 - 1) * ‖P.f_modif t‖
        ≤  t ^ (s.re / 2 - 1) * (21 / 10 * t ^ (-(1 : ℝ) / 2) * rexp (-π / t)) :=
      mul_le_mul_of_nonneg_left (norm_f_modif_le_of_lt_one ht hlt) (Real.rpow_nonneg ht.le _)
    refine hstep.trans ?_
    have hcomb : t ^ (s.re / 2 - 1) * (21 / 10 * t ^ (-(1 : ℝ) / 2) * rexp (-π / t))
        = 21 / 10 * (t ^ (s.re / 2 - 3 / 2) * rexp (-π / t)) := by
      rw [show s.re / 2 - 3 / 2 = (s.re / 2 - 1) + (-(1 : ℝ) / 2) by ring, Real.rpow_add ht]
      ring
    rw [hcomb]
    have hexp : t ^ (s.re / 2 - 3 / 2) ≤  t ^ (-130 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge ht hlt.le (by linarith)
    have hnn : (0 : ℝ) ≤  rexp (-π / t) := (Real.exp_pos _).le
    nlinarith [Real.rpow_pos_of_pos ht (-130 : ℝ), Real.rpow_pos_of_pos ht (s.re / 2 - 3 / 2)]
  · have hm : maj (1 : ℝ) = 21 / 10 * ((1 : ℝ) ^ (-130 : ℝ) * rexp (-π / 1)) := if_pos le_rfl
    rw [hm, f_modif_one]
    simp only [norm_zero, mul_zero]
    positivity
  · have hmaj : maj t = 21 / 10 * (t ^ (128 : ℝ) * rexp (-π * t)) := by
      simp [maj, not_le.2 hgt]
    rw [hmaj]
    have hstep : t ^ (s.re / 2 - 1) * ‖P.f_modif t‖
        ≤  t ^ (s.re / 2 - 1) * (21 / 10 * rexp (-π * t)) :=
      mul_le_mul_of_nonneg_left (norm_f_modif_le_of_one_lt hgt) (Real.rpow_nonneg ht.le _)
    refine hstep.trans ?_
    have hexp : t ^ (s.re / 2 - 1) ≤  t ^ (128 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hgt.le (by linarith)
    have hnn : (0 : ℝ) ≤  rexp (-π * t) := (Real.exp_pos _).le
    nlinarith [Real.rpow_pos_of_pos ht (128 : ℝ), Real.rpow_pos_of_pos ht (s.re / 2 - 1)]

/-- **Sharpened bound on the entire part of the completed zeta function.**
In the critical strip, `‖Λ₀ s‖ ≤  (10^152)`. -/
theorem norm_completedRiemannZeta₀_le {s : ℂ} (h0 : -256 ≤  s.re) (h1 : s.re ≤  257) :
    ‖completedRiemannZeta₀ s‖ ≤  (10^152) := by
  have hdef : completedRiemannZeta₀ s = mellin P.f_modif (s / 2) / 2 := rfl
  rw [hdef, norm_div, Complex.norm_ofNat]
  have hb : ‖mellin P.f_modif (s / 2)‖ ≤  ∫ t in Set.Ioi (0 : ℝ), maj t := by
    rw [mellin]
    refine norm_integral_le_of_norm_le integrableOn_maj ?_
    filter_upwards [self_mem_ae_restrict (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
    exact norm_integrand_le h0 h1 ht
  have := hb.trans integral_maj_le
  linarith

end TaoZetaWide256

end Height100Module17

section Height100Module18

open Complex Finset Metric
open scoped BigOperators
set_option autoImplicit false
set_option exponentiation.threshold 1024

namespace TaoZetaGlobal

lemma norm_iteratedDeriv_completedZeta (n : ℕ) :
    ‖iteratedDeriv n completedRiemannZeta₀ (1 / 2)‖ ≤ 
      n.factorial * (10^152) / (256 : ℝ) ^ n := by
  apply Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n (by norm_num)
    differentiable_completedZeta₀.diffContOnCl
  intro z hz
  have habs : |z.re - 1 / 2| ≤  (256 : ℝ) := by
    have h := Complex.abs_re_le_norm (z - (1 / 2 : ℂ))
    rw [mem_sphere_iff_norm.mp hz] at h
    simpa using h
  apply TaoZetaWide256.norm_completedRiemannZeta₀_le <;> linarith [(abs_le.mp habs).1, (abs_le.mp habs).2]

noncomputable def taylorTerm (z : ℂ) (n : ℕ) : ℂ :=
  (n.factorial : ℂ)⁻¹ • (z - 1 / 2) ^ n •
    iteratedDeriv n completedRiemannZeta₀ (1 / 2)

lemma norm_taylorTerm_le (z : ℂ) (n : ℕ) :
    ‖taylorTerm z n‖ ≤  (10^152) * (‖z - 1 / 2‖ / 256) ^ n := by
  have h := norm_iteratedDeriv_completedZeta n
  have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
  unfold taylorTerm
  simp only [norm_smul, norm_inv, Complex.norm_natCast, norm_pow]
  calc
    (n.factorial : ℝ)⁻¹ * (‖z - 1 / 2‖ ^ n *
        ‖iteratedDeriv n completedRiemannZeta₀ (1 / 2)‖) ≤ 
      (n.factorial : ℝ)⁻¹ * (‖z - 1 / 2‖ ^ n *
        (n.factorial * (10^152) / (256 : ℝ) ^ n)) := by gcongr
    _ = (10^152) * (‖z - 1 / 2‖ / 256) ^ n := by
      rw [div_pow]
      field_simp

/-- A uniform certified truncation bound, with no assumptions about computed coefficients. -/
lemma norm_taylor_remainder_le (z : ℂ) (hz : ‖z - 1 / 2‖ < 256) (N : ℕ) :
    ‖completedRiemannZeta₀ z - ∑ n ∈ range N, taylorTerm z n‖ ≤ 
      (10^152) * (‖z - 1 / 2‖ / 256) ^ N / (1 - ‖z - 1 / 2‖ / 256) := by
  let q : ℝ := ‖z - 1 / 2‖ / 256
  have hq0 : 0 ≤  q := by positivity
  have hq1 : q < 1 := by dsimp [q]; linarith
  have hs : HasSum (taylorTerm z) (completedRiemannZeta₀ z) :=
    Complex.hasSum_taylorSeries_of_entire differentiable_completedZeta₀ (1 / 2) z
  have htail : completedRiemannZeta₀ z - ∑ n ∈ range N, taylorTerm z n =
      ∑' n : ℕ, taylorTerm z (n + N) := by
    have h := hs.summable.sum_add_tsum_nat_add N
    rw [hs.tsum_eq] at h
    apply sub_eq_iff_eq_add.mpr
    simpa [add_comm] using h.symm
  rw [htail]
  have hgeo : HasSum (fun n : ℕ => ((10^152) * q ^ N) * q ^ n)
      (((10^152) * q ^ N) * (1 - q)⁻¹) :=
    (hasSum_geometric_of_lt_one hq0 hq1).mul_left ((10^152) * q ^ N)
  have hbound := tsum_of_norm_bounded hgeo (fun n : ℕ => by
    calc ‖taylorTerm z (n + N)‖ ≤  (10^152) * q ^ (n + N) := norm_taylorTerm_le z (n + N)
      _ = ((10^152) * q ^ N) * q ^ n := by rw [pow_add]; ring)
  simpa only [q, div_eq_mul_inv] using hbound

lemma norm_taylor_remainder_512 (z : ℂ) (hz : ‖z - 1 / 2‖ ≤  (213/2)) :
    ‖completedRiemannZeta₀ z - ∑ n ∈ range 512, taylorTerm z n‖ ≤  166 / 10 ^ 45 := by
  have hr := norm_taylor_remainder_le z (by linarith) 512
  have hq : ‖z - 1 / 2‖ / 256 ≤  (213 / 512 : ℝ) := by linarith
  have hq0 : 0 ≤  ‖z - 1 / 2‖ / 256 := by positivity
  apply hr.trans
  calc
    (10^152) * (‖z - 1 / 2‖ / 256) ^ 512 / (1 - ‖z - 1 / 2‖ / 256) ≤ 
        (10^152) * (213 / 512 : ℝ) ^ 512 / (1 - 213 / 512) := by
      gcongr
    _ ≤  166 / 10 ^ 45 := by norm_num

end TaoZetaGlobal

end Height100Module18

section Height100Module19

open Complex MeasureTheory Set Filter Asymptotics
open scoped Topology
set_option autoImplicit false

namespace TaoZetaCertificate

local instance : NormSMulClass ℝ ℂ := ⟨fun r x => by
  simp [Complex.norm_def, Complex.normSq, Real.norm_eq_abs, abs_mul]⟩

noncomputable def logKernel : ℕ → ℝ → ℂ
  | 0 => ZetaSix.P.f_modif
  | n + 1 => fun t => Real.log t • logKernel n t

lemma logKernel_eq (n : ℕ) (t : ℝ) :
    logKernel n t = (Real.log t) ^ n • ZetaSix.P.f_modif t := by
  induction n with
  | zero => simp [logKernel]
  | succ n ih => simp [logKernel, ih, pow_succ, smul_smul, mul_comm]; ring

lemma logKernel_locallyIntegrable (n : ℕ) :
    LocallyIntegrableOn (logKernel n) (Set.Ioi 0) := by
  induction n with
  | zero => exact ZetaSix.P.hf_modif_int
  | succ n ih =>
    exact MeasureTheory.LocallyIntegrableOn.continuousOn_smul isOpen_Ioi.isLocallyClosed ih
      (fun t ht => (Real.continuousAt_log (ne_of_gt ht)).continuousWithinAt)

lemma logKernel_top (n : ℕ) (r : ℝ) :
    logKernel n =O[atTop] (fun t : ℝ => t ^ r) := by
  induction n generalizing r with
  | zero =>
    simpa [logKernel, WeakFEPair.toStrongFEPair] using ZetaSix.P.toStrongFEPair.hf_top r
  | succ n ih =>
    have h := isBigO_rpow_top_log_smul (a := -(r - 1)) (b := -r) (by linarith)
      (by simpa only [neg_neg] using ih (r - 1))
    simpa only [neg_neg, logKernel] using h

lemma logKernel_zero (n : ℕ) (r : ℝ) :
    logKernel n =O[𝓝[>] 0] (fun t : ℝ => t ^ r) := by
  induction n generalizing r with
  | zero =>
    simpa [logKernel, WeakFEPair.toStrongFEPair] using ZetaSix.P.toStrongFEPair.hf_zero r
  | succ n ih =>
    have h := isBigO_rpow_zero_log_smul (a := -(r + 1)) (b := -r) (by linarith)
      (by simpa only [neg_neg] using ih (r + 1))
    simpa only [neg_neg, logKernel] using h

lemma logKernel_mellin_hasDerivAt (n : ℕ) (s : ℂ) :
    HasDerivAt (mellin (logKernel n)) (mellin (logKernel (n + 1)) s) s := by
  exact (mellin_hasDerivAt_of_isBigO_rpow (logKernel_locallyIntegrable n)
    (logKernel_top n (-(s.re + 1))) (by linarith)
    (logKernel_zero n (-(s.re - 1))) (by linarith)).2

lemma logKernel_mellin_convergent (n : ℕ) (s : ℂ) :
    MellinConvergent (logKernel n) s := by
  exact mellinConvergent_of_isBigO_rpow (logKernel_locallyIntegrable n)
    (logKernel_top n (-(s.re + 1))) (by linarith)
    (logKernel_zero n (-(s.re - 1))) (by linarith)

lemma iteratedDeriv_mellin_kernel (n : ℕ) :
    iteratedDeriv n (mellin ZetaSix.P.f_modif) = mellin (logKernel n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun s => (logKernel_mellin_hasDerivAt n s).deriv

lemma completedZeta_derivative_moment (n : ℕ) (s : ℂ) :
    iteratedDeriv n completedRiemannZeta₀ s =
      mellin (logKernel n) (s / 2) / (2 : ℂ) ^ (n + 1) := by
  have hf : Differentiable ℂ (mellin ZetaSix.P.f_modif) :=
    fun s => (logKernel_mellin_hasDerivAt 0 s).differentiableAt
  have he : completedRiemannZeta₀ =
      (fun s : ℂ => mellin ZetaSix.P.f_modif ((1 / 2 : ℂ) * s) / 2) := by
    ext z
    change mellin ZetaSix.P.f_modif (z / 2) / 2 = _
    congr 2
    ring
  rw [he, iteratedDeriv_div_const]
  rw [iteratedDeriv_comp_const_mul hf.contDiff, iteratedDeriv_mellin_kernel]
  have hs : (1 / 2 : ℂ) * s = s / 2 := by ring
  dsimp only
  rw [hs]
  rw [pow_succ, div_pow, one_pow]
  field_simp

end TaoZetaCertificate

end Height100Module19

section Height100Module20

open Complex MeasureTheory Set HurwitzZeta
set_option autoImplicit false

namespace TaoZetaCertificate

noncomputable def momentIntegrand (n : ℕ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ ((1 / 4 : ℂ) - 1) • logKernel (2 * n) t

noncomputable def outerIntegrand (n : ℕ) (t : ℝ) : ℂ :=
  ((t ^ (-3 / 4 : ℝ) * Real.log t ^ (2 * n) * (evenKernel 0 t - 1) : ℝ) : ℂ)

lemma momentIntegrand_outer (n : ℕ) {t : ℝ} (ht : 1 < t) :
    momentIntegrand n t = outerIntegrand n t := by
  have ht0 : 0 ≤  t := by linarith
  unfold momentIntegrand outerIntegrand
  rw [logKernel_eq, ZetaSix.f_modif_of_one_lt ht]
  have he : (1 / 4 : ℂ) - 1 = ((-3 / 4 : ℝ) : ℂ) := by norm_num
  rw [he, ← Complex.ofReal_cpow ht0]
  simp only [Complex.real_smul, smul_eq_mul]
  push_cast
  ring

lemma momentIntegrand_inner (n : ℕ) {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    momentIntegrand n t =
      ((t ^ (-5 / 4 : ℝ) * Real.log t ^ (2 * n) *
        (evenKernel 0 (1 / t) - 1) : ℝ) : ℂ) := by
  unfold momentIntegrand
  rw [logKernel_eq, ZetaSix.f_modif_of_lt_one ht ht1, ZetaSix.evenKernel_eq_of_pos ht]
  have he : (1 / 4 : ℂ) - 1 = ((-3 / 4 : ℝ) : ℂ) := by norm_num
  rw [he, ← Complex.ofReal_cpow ht.le]
  have hpow : t ^ (-5 / 4 : ℝ) = t ^ (-3 / 4 : ℝ) * t ^ (-(1 : ℝ) / 2) := by
    rw [← Real.rpow_add ht]
    norm_num
  rw [hpow]
  simp only [Complex.real_smul, smul_eq_mul]
  push_cast
  ring

private lemma reciprocal_integrand (n : ℕ) (t : ℝ) (ht : t ∈ Set.Ioi (0 : ℝ)) :
    (|(-1 : ℝ)| * t ^ ((-1 : ℝ) - 1)) • (Set.Ioi 1).indicator (outerIntegrand n) (t ^ (-1 : ℝ)) =
      (Set.Ioo (0 : ℝ) 1).indicator (momentIntegrand n) t := by
  have ht0 : 0 < t := ht
  rw [Real.rpow_neg_one]
  rcases lt_or_ge t 1 with h | h
  · have hinv : 1 < t⁻¹ := by rw [lt_inv_comm₀ (by norm_num) ht0]; simpa using h
    rw [indicator_of_mem (show t ∈ Set.Ioo (0 : ℝ) 1 from ⟨ht0, h⟩),
      indicator_of_mem (show t⁻¹ ∈ Set.Ioi (1 : ℝ) from hinv), momentIntegrand_inner n ht0 h]
    unfold outerIntegrand
    have hpow : (t⁻¹) ^ (-3 / 4 : ℝ) = t ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_neg_one t, ← Real.rpow_mul ht0.le]
      norm_num
    have hlog : Real.log (t⁻¹) ^ (2 * n) = Real.log t ^ (2 * n) := by
      rw [Real.log_inv, Even.neg_pow (even_two_mul n)]
    rw [hpow, hlog]
    have he : t ^ (-2 : ℝ) * t ^ (3 / 4 : ℝ) = t ^ (-(5 / 4) : ℝ) := by
      rw [← Real.rpow_add ht0]
      norm_num
    norm_num only [abs_neg, abs_one, one_mul]
    rw [Complex.real_smul]
    push_cast
    rw [← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, he]
    simp only [one_div]
  · have hinv : t⁻¹ ≤  1 := by rw [inv_le_one_iff₀]; right; exact h
    have hmem1 : t ∉ Set.Ioo (0:ℝ) 1 := by intro hm; linarith [hm.2]
    have hmem2 : t⁻¹ ∉ Set.Ioi (1:ℝ) := by simpa [Set.mem_Ioi] using not_lt.mpr hinv
    rw [indicator_of_notMem hmem1, indicator_of_notMem hmem2]
    simp

lemma integral_moment_inner (n : ℕ) :
    (∫ t in Set.Ioc (0 : ℝ) 1, momentIntegrand n t) = ∫ t in Set.Ioi 1, outerIntegrand n t := by
  let outerIndicator105 : ℝ → ℂ := (Set.Ioi 1).indicator (outerIntegrand n)
  have h := integral_comp_rpow_Ioi outerIndicator105 (by norm_num : (-1 : ℝ) ≠ 0)
  change (∫ x : ℝ in Set.Ioi 0, (|(-1 : ℝ)| * x ^ ((-1 : ℝ) - 1)) • outerIndicator105 (x ^ (-1 : ℝ)) ∂volume)
    = ∫ y : ℝ in Set.Ioi 0, outerIndicator105 y ∂volume at h
  have hInt : (∫ t in Set.Ioi (0 : ℝ), outerIndicator105 t) = ∫ t in Set.Ioi 1, outerIntegrand n t := by
    dsimp only [outerIndicator105]
    rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi, Ioi_inter_Ioi]
    rw [show max (1:ℝ) 0 = 1 by norm_num]
  rw [hInt, setIntegral_congr_fun measurableSet_Ioi (reciprocal_integrand n)] at h
  rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    show Set.Ioo (0 : ℝ) 1 ∩ Set.Ioi 0 = Set.Ioo (0 : ℝ) 1 by ext t; simp; tauto] at h
  rw [← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := 1))]
  exact h

lemma mellin_even_moment_folded (n : ℕ) :
    mellin (logKernel (2 * n)) (1 / 4) = 2 * ∫ t in Set.Ioi 1, outerIntegrand n t := by
  have hi : IntegrableOn (momentIntegrand n) (Set.Ioi (0 : ℝ)) :=
    logKernel_mellin_convergent (2 * n) (1 / 4)
  have hi0 := hi.mono_set (Ioc_subset_Ioi_self : Set.Ioc (0 : ℝ) 1 ⊆ Set.Ioi 0)
  have hi1 := hi.mono_set (Ioi_subset_Ioi (show (0 : ℝ) ≤  1 by norm_num))
  change (∫ t in Set.Ioi (0 : ℝ), momentIntegrand n t) = _
  rw [show Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 from (Ioc_union_Ioi_eq_Ioi zero_le_one).symm]
  rw [setIntegral_union (by simp [Set.disjoint_left]) measurableSet_Ioi hi0 hi1,
    integral_moment_inner n,
    setIntegral_congr_fun measurableSet_Ioi (fun t ht => momentIntegrand_outer n ht)]
  ring

lemma even_derivative_moment_folded (n : ℕ) :
    iteratedDeriv (2 * n) completedRiemannZeta₀ (1 / 2) =
      (∫ t in Set.Ioi 1, outerIntegrand n t) / (2 : ℂ) ^ (2 * n) := by
  rw [completedZeta_derivative_moment]
  have hc : (1 / 2 : ℂ) / 2 = 1 / 4 := by norm_num
  rw [hc, mellin_even_moment_folded, pow_succ]
  field_simp

end TaoZetaCertificate

end Height100Module20

section Height100Module21

open Complex MeasureTheory Set
open scoped ComplexConjugate
set_option autoImplicit false

namespace TaoZetaCertificate

lemma odd_taylor_derivative_zero (n : ℕ) :
    iteratedDeriv (2 * n + 1) completedRiemannZeta₀ (1 / 2) = 0 := by
  have hf : (fun z => completedRiemannZeta₀ (1 - z)) = completedRiemannZeta₀ :=
    funext completedRiemannZeta₀_one_sub
  have h := congrFun (congrArg (iteratedDeriv (2 * n + 1)) hf) (1 / 2)
  rw [iteratedDeriv_comp_const_sub] at h
  simp only [pow_add, pow_mul, one_pow, mul_one, mul_neg, neg_one_mul, one_smul] at h ⊢
  have harg : (1 : ℂ) - 1 / 2 = 1 / 2 := by norm_num
  rw [harg] at h
  have hcoef : ((((-1 : ℂ) ^ 2) ^ n) * (-1 : ℂ) ^ 1) = -1 := by
    rw [neg_one_sq, one_pow, one_mul, pow_one]
  rw [hcoef, neg_one_smul] at h
  linear_combination (-1/2 : ℂ) * h

open Complex MeasureTheory Set
open scoped ComplexConjugate
lemma conj_kernel {t : ℝ} (ht : 0 < t) :
    conj (ZetaSix.P.f_modif t) = ZetaSix.P.f_modif t := by
  rcases lt_trichotomy t 1 with h | rfl | h
  · rw [ZetaSix.f_modif_of_lt_one ht h]
    simp
  · rw [ZetaSix.f_modif_one]
    simp
  · rw [ZetaSix.f_modif_of_one_lt h]
    simp

lemma completedZeta_conj (s : ℂ) :
    completedRiemannZeta₀ (conj s) = conj (completedRiemannZeta₀ s) := by
  change mellin ZetaSix.P.f_modif (conj s / 2) / 2 =
    conj (mellin ZetaSix.P.f_modif (s / 2) / 2)
  rw [map_div₀, map_ofNat]
  congr 1
  rw [mellin, mellin]
  have hconj : (starRingEnd ℂ) (∫ t : ℝ in Set.Ioi 0, (↑t : ℂ) ^ (s / 2 - 1) • ZetaSix.P.f_modif t)
      = ∫ t : ℝ in Set.Ioi 0, (starRingEnd ℂ) ((↑t : ℂ) ^ (s / 2 - 1) • ZetaSix.P.f_modif t) := by
    exact (integral_conj (f := fun t : ℝ => (↑t : ℂ) ^ (s / 2 - 1) • ZetaSix.P.f_modif t) (μ := volume.restrict (Set.Ioi 0))).symm
  change (∫ t : ℝ in Set.Ioi 0, (↑t : ℂ) ^ (conj s / 2 - 1) • ZetaSix.P.f_modif t ∂volume)
    = conj (∫ t : ℝ in Set.Ioi 0, (↑t : ℂ) ^ (s / 2 - 1) • ZetaSix.P.f_modif t ∂volume)
  rw [hconj]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht0 : 0 < t := ht
  have htarg : (t : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg ht0.le]
    exact ne_of_lt Real.pi_pos
  have he : conj s / 2 - 1 = conj (s / 2 - 1) := by
    simp only [map_sub, map_div₀, map_one, map_ofNat]
  dsimp only
  rw [he, Complex.cpow_conj _ _ htarg]
  simp only [smul_eq_mul, map_mul, conj_ofReal, conj_kernel ht0]
end TaoZetaCertificate

end Height100Module21

section Height100Module22

open Complex Finset Metric Filter
namespace CertifiedComplexTaylor
open RH106Proof.RH1000Analytic.CertifiedTaylorQuadrature

noncomputable def polynomial (f : ℂ → ℂ) (c : ℂ) (N : ℕ) (z : ℂ) : ℂ :=
  ∑ n ∈ range N, coefficient f c n*(z-c)^n
noncomputable def remainder (f : ℂ → ℂ) (c : ℂ) (N : ℕ) (z : ℂ) : ℂ :=
  f z-polynomial f c N z

lemma series_sum (f : ℂ → ℂ) (hf : Differentiable ℂ f) (c z : ℂ) :
    HasSum (fun n : ℕ => coefficient f c n*(z-c)^n) (f z) := by
  have h := Complex.hasSum_taylorSeries_of_entire hf c z
  convert h using 1
  ext n
  simp only [coefficient,smul_eq_mul]
  ring

lemma remainder_eq_tsum (f : ℂ → ℂ) (hf : Differentiable ℂ f) (c z : ℂ) (N : ℕ) :
    remainder f c N z = ∑' n : ℕ, coefficient f c (n+N)*(z-c)^(n+N) := by
  have hs := series_sum f hf c z
  have h := hs.summable.sum_add_tsum_nat_add N
  rw [hs.tsum_eq] at h
  unfold remainder polynomial
  apply sub_eq_iff_eq_add.mpr
  simpa [add_comm] using h.symm

lemma remainder_bound (f : ℂ → ℂ) (hf : Differentiable ℂ f) (c : ℂ)
    (R M r : ℝ) (hR : 0< R) (hM : 0≤ M) (hr : 0≤ r) (hrR : r< R)
    (hb : ∀ z ∈ sphere c R, ‖f z‖≤ M) (N : ℕ) (z : ℂ) (hz : ‖z-c‖≤ r) :
    ‖remainder f c N z‖≤ M*(r/R)^N/(1-r/R) := by
  have hq0 : 0≤ r/R := div_nonneg hr hR.le
  have hq1 : r/R<1 := (div_lt_one hR).mpr hrR
  rw [remainder_eq_tsum f hf c z N]
  have hgeo := (hasSum_geometric_of_lt_one hq0 hq1).mul_left (M*(r/R)^N)
  have hterms : ∀ n : ℕ, ‖coefficient f c (n+N)*(z-c)^(n+N)‖ ≤  (M*(r/R)^N)*(r/R)^n := by
    intro n
    rw [norm_mul,norm_pow]
    calc
      _ ≤  (M/R^(n+N))*r^(n+N) := by
        gcongr
        exact coefficient_bound f hf c R M hR hb (n+N)
      _ = _ := by rw [div_pow,div_pow,pow_add,pow_add]; ring
  simpa only [div_eq_mul_inv] using tsum_of_norm_bounded hgeo hterms

lemma coefficient_sub (f g : ℂ → ℂ) (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (c : ℂ) (n : ℕ) :
    coefficient (fun z => f z-g z) c n = coefficient f c n-coefficient g c n := by
  unfold coefficient
  change iteratedDeriv n (f-g) c/(n.factorial:ℂ)=_
  rw [iteratedDeriv_sub hf.contDiff.contDiffAt hg.contDiff.contDiffAt,sub_div]

/-- Uniform global approximation on one circle transfers to every local Taylor coefficient. -/
lemma coefficient_error (f g : ℂ → ℂ) (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (c : ℂ) (R δ : ℝ) (hR : 0< R) (hb : ∀ z ∈ sphere c R, ‖f z-g z‖≤ δ) (n : ℕ) :
    ‖coefficient f c n-coefficient g c n‖≤ δ/R^n := by
  rw [← coefficient_sub f g hf hg]
  exact coefficient_bound _ (hf.sub hg) c R δ hR hb n

end CertifiedComplexTaylor

end Height100Module22

section Height100Module23

open Complex MeasureTheory Set HurwitzZeta Real
open scoped Real
set_option autoImplicit false

namespace TaoZetaWide
open ZetaSix

noncomputable def maj (t : ℝ) : ℝ :=
  if t ≤  1 then 21 / 10 * (t ^ (-14 : ℝ) * rexp (-π / t))
  else 21 / 10 * (t ^ (12 : ℝ) * rexp (-π * t))

lemma integrableOn_outer :
    IntegrableOn (fun t : ℝ => t ^ (12 : ℝ) * rexp (-π * t)) (Set.Ioi 1) := by
  simpa only [Real.rpow_ofNat] using
    (ZetaSix.integrableOn_pow_mul_exp 12).mono_set (Ioi_subset_Ioi zero_le_one)

lemma outer_le :
    (∫ t in Set.Ioi (1 : ℝ), t ^ (12 : ℝ) * rexp (-π * t)) ≤  (640 : ℝ) / (21 / 10) := by
  have h := MeasureTheory.setIntegral_mono_set
    (ZetaSix.integrableOn_pow_mul_exp 12)
    (Filter.Eventually.of_forall (fun x : ℝ => by positivity :
      ∀ x : ℝ, 0 ≤  x ^ 12 * rexp (-π * x)))
    (Filter.Eventually.of_forall (Ioi_subset_Ioi (show (0 : ℝ) ≤  1 by norm_num)))
  simp only [Real.rpow_ofNat] at *
  rw [ZetaSix.integral_pow_mul_exp] at h
  have hp : (3 : ℝ) ^ 13 ≤  π ^ 13 := pow_le_pow_left₀ (by norm_num) Real.pi_gt_three.le 13
  have hpi : (0 : ℝ) < π ^ 13 := by positivity
  have hb : (Nat.factorial 12 : ℝ) / π ^ 13 ≤  640 / (21 / 10) := by
    rw [div_le_iff₀ hpi]
    norm_num [Nat.factorial] at *
    nlinarith
  exact h.trans hb

/-- The kernel of the substituted integral: `u^{-1/2} e^{-π u}` cut off below `1`. -/
private noncomputable def gInd : ℝ → ℝ :=
  Set.indicator (Set.Ioi 1) fun u => u ^ (12 : ℝ) * rexp (-π * u)

private lemma gInd_integrableOn : IntegrableOn gInd (Set.Ioi (0 : ℝ)) := by
  rw [gInd]
  exact (integrableOn_outer.integrable_indicator measurableSet_Ioi).integrableOn

private lemma integral_gInd : (∫ y in Set.Ioi (0 : ℝ), gInd y)
    = ∫ u in Set.Ioi (1 : ℝ), u ^ (12 : ℝ) * rexp (-π * u) := by
  rw [gInd, MeasureTheory.integral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, Set.Ioi_inter_Ioi]
  norm_num

private lemma cov_ptwise (x : ℝ) (hx : x ∈ Set.Ioi (0 : ℝ)) :
    (|(-1 : ℝ)| * x ^ ((-1 : ℝ) - 1)) • gInd (x ^ (-1 : ℝ))
      = (Set.Ioo (0 : ℝ) 1).indicator (fun x => x ^ (-14 : ℝ) * rexp (-π / x)) x := by
  have hx0 : 0 < x := hx
  have hinv : x ^ (-1 : ℝ) = x⁻¹ := by rw [Real.rpow_neg_one]
  rcases lt_or_ge x 1 with h | h
  · have h1 : (1 : ℝ) < x⁻¹ := by rw [lt_inv_comm₀ (by norm_num) hx0]; simpa using h
    rw [Set.indicator_of_mem (show x ∈ Set.Ioo (0 : ℝ) 1 from ⟨hx0, h⟩), gInd, hinv,
      Set.indicator_of_mem (Set.mem_Ioi.mpr h1)]
    have hd : -π * x⁻¹ = -π / x := by field_simp
    have hpow : (x⁻¹) ^ (12 : ℝ) = x ^ (-12 : ℝ) := by
      rw [← Real.rpow_neg_one x, ← Real.rpow_mul hx0.le]
      norm_num
    rw [hd, hpow, smul_eq_mul]
    have hxx : x ^ ((-1 : ℝ) - 1) * x ^ (-12 : ℝ) = x ^ (-14 : ℝ) := by
      rw [← Real.rpow_add hx0]
      norm_num
    rw [show |(-1 : ℝ)| = 1 by norm_num, one_mul, ← mul_assoc, hxx]
  · have h1 : x⁻¹ ≤  1 := by rw [inv_le_one_iff₀]; right; exact h
    rw [Set.indicator_of_notMem (by simp; intro _; exact h), gInd, hinv,
      Set.indicator_of_notMem (by simp [not_lt.2 h1])]
    simp

lemma integrableOn_inner :
    IntegrableOn (fun x : ℝ => x ^ (-14 : ℝ) * rexp (-π / x)) (Set.Ioc (0 : ℝ) 1) := by
  have h1 : IntegrableOn
      (fun x : ℝ => (|(-1 : ℝ)| * x ^ ((-1 : ℝ) - 1)) • gInd (x ^ (-1 : ℝ))) (Set.Ioi 0) :=
    (MeasureTheory.integrableOn_Ioi_comp_rpow_iff gInd (by norm_num : (-1 : ℝ) ≠ 0)).mpr
      gInd_integrableOn
  have h2 : IntegrableOn
      ((Set.Ioo (0 : ℝ) 1).indicator fun x => x ^ (-14 : ℝ) * rexp (-π / x)) (Set.Ioi 0) :=
    h1.congr_fun cov_ptwise measurableSet_Ioi
  have h3 := (MeasureTheory.integrable_indicator_iff measurableSet_Ioo).mp h2
  rw [IntegrableOn, Measure.restrict_restrict measurableSet_Ioo,
    show Set.Ioo (0 : ℝ) 1 ∩ Set.Ioi 0 = Set.Ioo (0 : ℝ) 1 by
      ext x; simp only [mem_inter_iff, Set.mem_Ioo, Set.mem_Ioi]; tauto] at h3
  rw [IntegrableOn, ← MeasureTheory.Measure.restrict_congr_set
    (Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := 1))]
  exact h3

lemma integral_inner : (∫ x in Set.Ioc (0 : ℝ) 1, x ^ (-14 : ℝ) * rexp (-π / x))
    = ∫ u in Set.Ioi (1 : ℝ), u ^ (12 : ℝ) * rexp (-π * u) := by
  have hcov := MeasureTheory.integral_comp_rpow_Ioi gInd (by norm_num : (-1 : ℝ) ≠ 0)
  rw [integral_gInd] at hcov
  rw [setIntegral_congr_fun measurableSet_Ioi cov_ptwise] at hcov
  rw [MeasureTheory.integral_indicator measurableSet_Ioo, Measure.restrict_restrict
    measurableSet_Ioo, show Set.Ioo (0 : ℝ) 1 ∩ Set.Ioi 0 = Set.Ioo (0 : ℝ) 1 by
      ext x; simp only [mem_inter_iff, Set.mem_Ioo, Set.mem_Ioi]; tauto] at hcov
  rw [← MeasureTheory.Measure.restrict_congr_set (Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := 1))]
  exact hcov

lemma integrableOn_maj_Ioc : IntegrableOn maj (Set.Ioc (0 : ℝ) 1) := by
  have h : IntegrableOn (fun x : ℝ => 21 / 10 * (x ^ (-14 : ℝ) * rexp (-π / x)))
      (Set.Ioc (0 : ℝ) 1) := integrableOn_inner.const_mul (21 / 10)
  refine h.congr_fun ?_ measurableSet_Ioc
  intro t ht
  simp [maj, ht.2]

lemma integrableOn_maj_Ioi : IntegrableOn maj (Set.Ioi (1 : ℝ)) := by
  have h : IntegrableOn (fun t : ℝ => 21 / 10 * (t ^ (12 : ℝ) * rexp (-π * t)))
      (Set.Ioi (1 : ℝ)) := integrableOn_outer.const_mul (21 / 10)
  refine h.congr_fun ?_ measurableSet_Ioi
  intro t ht
  simp [maj, not_le.2 (Set.mem_Ioi.mp ht)]

lemma integrableOn_maj : IntegrableOn maj (Set.Ioi 0) := by
  rw [show Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 from (Ioc_union_Ioi_eq_Ioi zero_le_one).symm]
  exact integrableOn_maj_Ioc.union integrableOn_maj_Ioi

lemma integral_maj_le : ∫ t in Set.Ioi (0 : ℝ), maj t ≤  1280 := by
  have hsplit : ∫ t in Set.Ioi (0 : ℝ), maj t
      = (∫ t in Set.Ioc (0 : ℝ) 1, maj t) + ∫ t in Set.Ioi (1 : ℝ), maj t := by
    rw [show Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 from (Ioc_union_Ioi_eq_Ioi zero_le_one).symm]
    exact setIntegral_union (by simp [Set.disjoint_left]) measurableSet_Ioi
      integrableOn_maj_Ioc integrableOn_maj_Ioi
  have h1 : ∫ t in Set.Ioc (0 : ℝ) 1, maj t
      = 21 / 10 * ∫ u in Set.Ioi (1 : ℝ), u ^ (12 : ℝ) * rexp (-π * u) := by
    rw [setIntegral_congr_fun measurableSet_Ioc
      (g := fun t : ℝ => 21 / 10 * (t ^ (-14 : ℝ) * rexp (-π / t)))
      (fun t ht => by simp [maj, ht.2]), integral_const_mul, integral_inner]
  have h2 : ∫ t in Set.Ioi (1 : ℝ), maj t
      = 21 / 10 * ∫ u in Set.Ioi (1 : ℝ), u ^ (12 : ℝ) * rexp (-π * u) := by
    rw [setIntegral_congr_fun measurableSet_Ioi
      (g := fun t : ℝ => 21 / 10 * (t ^ (12 : ℝ) * rexp (-π * t)))
      (fun t ht => by simp [maj, not_le.2 (Set.mem_Ioi.mp ht)]), integral_const_mul]
  rw [hsplit, h1, h2]
  have hJ := outer_le
  linarith

lemma norm_integrand_le {s : ℂ} (h0 : -24 ≤  s.re) (h1 : s.re ≤  25) {t : ℝ} (ht : 0 < t) :
    ‖(t : ℂ) ^ (s / 2 - 1) • P.f_modif t‖ ≤  maj t := by
  rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht,
    show (s / 2 - 1).re = s.re / 2 - 1 by simp]
  rcases lt_trichotomy t 1 with hlt | rfl | hgt
  · have hmaj : maj t = 21 / 10 * (t ^ (-14 : ℝ) * rexp (-π / t)) := by simp [maj, hlt.le]
    rw [hmaj]
    have hstep : t ^ (s.re / 2 - 1) * ‖P.f_modif t‖
        ≤  t ^ (s.re / 2 - 1) * (21 / 10 * t ^ (-(1 : ℝ) / 2) * rexp (-π / t)) :=
      mul_le_mul_of_nonneg_left (norm_f_modif_le_of_lt_one ht hlt) (Real.rpow_nonneg ht.le _)
    refine hstep.trans ?_
    have hcomb : t ^ (s.re / 2 - 1) * (21 / 10 * t ^ (-(1 : ℝ) / 2) * rexp (-π / t))
        = 21 / 10 * (t ^ (s.re / 2 - 3 / 2) * rexp (-π / t)) := by
      rw [show s.re / 2 - 3 / 2 = (s.re / 2 - 1) + (-(1 : ℝ) / 2) by ring, Real.rpow_add ht]
      ring
    rw [hcomb]
    have hexp : t ^ (s.re / 2 - 3 / 2) ≤  t ^ (-14 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge ht hlt.le (by linarith)
    have hnn : (0 : ℝ) ≤  rexp (-π / t) := (Real.exp_pos _).le
    nlinarith [Real.rpow_pos_of_pos ht (-14 : ℝ), Real.rpow_pos_of_pos ht (s.re / 2 - 3 / 2)]
  · have hm : maj (1 : ℝ) = 21 / 10 * ((1 : ℝ) ^ (-14 : ℝ) * rexp (-π / 1)) := if_pos le_rfl
    rw [hm, f_modif_one]
    simp only [norm_zero, mul_zero]
    positivity
  · have hmaj : maj t = 21 / 10 * (t ^ (12 : ℝ) * rexp (-π * t)) := by
      simp [maj, not_le.2 hgt]
    rw [hmaj]
    have hstep : t ^ (s.re / 2 - 1) * ‖P.f_modif t‖
        ≤  t ^ (s.re / 2 - 1) * (21 / 10 * rexp (-π * t)) :=
      mul_le_mul_of_nonneg_left (norm_f_modif_le_of_one_lt hgt) (Real.rpow_nonneg ht.le _)
    refine hstep.trans ?_
    have hexp : t ^ (s.re / 2 - 1) ≤  t ^ (12 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hgt.le (by linarith)
    have hnn : (0 : ℝ) ≤  rexp (-π * t) := (Real.exp_pos _).le
    nlinarith [Real.rpow_pos_of_pos ht (12 : ℝ), Real.rpow_pos_of_pos ht (s.re / 2 - 1)]

/-- **Sharpened bound on the entire part of the completed zeta function.**
In the critical strip, `‖Λ₀ s‖ ≤  640`. -/
theorem norm_completedRiemannZeta₀_le {s : ℂ} (h0 : -24 ≤  s.re) (h1 : s.re ≤  25) :
    ‖completedRiemannZeta₀ s‖ ≤  640 := by
  have hdef : completedRiemannZeta₀ s = mellin P.f_modif (s / 2) / 2 := rfl
  rw [hdef, norm_div, Complex.norm_ofNat]
  have hb : ‖mellin P.f_modif (s / 2)‖ ≤  ∫ t in Set.Ioi (0 : ℝ), maj t := by
    rw [mellin]
    refine norm_integral_le_of_norm_le integrableOn_maj ?_
    filter_upwards [self_mem_ae_restrict (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
    exact norm_integrand_le h0 h1 ht
  have := hb.trans integral_maj_le
  linarith

end TaoZetaWide

end Height100Module23

section Height100Module24

open Complex Metric TaoZetaCertificate
open scoped ComplexConjugate
namespace CertifiedLocalXi

noncomputable def xi (s : ℂ) : ℂ :=
  1/2+s*(s-1)/2*completedRiemannZeta₀ s
noncomputable def center (T : ℝ) : ℂ := 1/2+(T:ℂ)*I

lemma xi_entire : Differentiable ℂ xi := by
  unfold xi
  have hΛ := differentiable_completedZeta₀
  fun_prop


lemma deriv_bound_from_unit_ball (f : ℂ → ℂ) (hf : Differentiable ℂ f) (c : ℂ) (δ : ℝ)
    (hb : ∀ z, ‖z-c‖≤ 1 → ‖f z‖≤ δ) (z : ℂ) (hz : ‖z-c‖≤ 3/4) :
    ‖deriv f z‖≤ 4*δ := by
  have hcircle : ∀ w ∈ sphere z (1/4:ℝ), ‖f w‖≤ δ := by
    intro w hw
    apply hb
    calc
      ‖w-c‖ = ‖(w-z)+(z-c)‖ := by congr 1; ring
      _ ≤  ‖w-z‖+‖z-c‖ := norm_add_le _ _
      _ ≤  1 := by rw [mem_sphere_iff_norm.mp hw]; linarith
  have h := RH1000Analytic.CertifiedTaylorQuadrature.coefficient_bound f hf z (1/4) δ (by norm_num) hcircle 1
  norm_num [RH1000Analytic.CertifiedTaylorQuadrature.coefficient] at h
  linarith

lemma lipschitz_from_unit_ball (f : ℂ → ℂ) (hf : Differentiable ℂ f) (c : ℂ) (δ : ℝ)
    (hb : ∀ z, ‖z-c‖≤ 1 → ‖f z‖≤ δ) (z w : ℂ)
    (hz : ‖z-c‖≤ 3/4) (hw : ‖w-c‖≤ 3/4) :
    ‖f z-f w‖≤ 4*δ*‖z-w‖ := by
  exact Convex.norm_image_sub_le_of_norm_deriv_le (fun x _ => hf x)
    (fun x hx => deriv_bound_from_unit_ball f hf c δ hb x (mem_closedBall_iff_norm.mp hx))
    (convex_closedBall c (3/4)) (mem_closedBall_iff_norm.mpr hw) (mem_closedBall_iff_norm.mpr hz)

lemma critical_projection_distance (z : ℂ) : ‖z-center z.im‖=|z.re-1/2| := by
  have he : z-center z.im=((z.re-1/2:ℝ):ℂ) := by
    apply Complex.ext <;> simp [center]
  rw [he,Complex.norm_real,Real.norm_eq_abs]

lemma critical_projection_in_ball (T : ℝ) (z : ℂ) :
    ‖center z.im-center T‖≤ ‖z-center T‖ := by
  have he : center z.im-center T=((z.im-T:ℝ):ℂ)*I := by unfold center; push_cast; ring
  rw [he,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  simpa [center] using Complex.abs_im_le_norm (z-center T)

lemma imaginary_error_from_critical_reality (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (T δ : ℝ) (hb : ∀ z, ‖z-center T‖≤ 1 → ‖f z‖≤ δ)
    (hcritical : ∀ y : ℝ, ‖center y-center T‖≤ 3/4 → (f (center y)).im=0)
    (z : ℂ) (hz : ‖z-center T‖≤ 3/4) :
    |(f z).im|≤ 4*δ*|z.re-1/2| := by
  have hw := (critical_projection_in_ball T z).trans hz
  have hl := lipschitz_from_unit_ball f hf (center T) δ hb z (center z.im) hz hw
  rw [critical_projection_distance] at hl
  have he : (f z).im=(f z-f (center z.im)).im := by
    rw [sub_im,hcritical z.im hw,sub_zero]
  rw [he]
  exact (Complex.abs_im_le_norm _).trans hl


lemma xi_critical_real (T : ℝ) : (xi (center T)).im=0 := by
  have hc : conj (center T)=1-center T := by
    apply Complex.ext <;> simp [center]
    ring
  have he := TaoZetaCertificate.completedZeta_conj (center T)
  rw [hc,completedRiemannZeta₀_one_sub] at he
  have hi := congrArg Complex.im he
  simp only [conj_im] at hi
  have hΛ : (completedRiemannZeta₀ (center T)).im=0 := by linarith
  have hf : (center T*(center T-1)/2).im=0 := by
    norm_num [center,mul_im]
    ring
  unfold xi
  simp [mul_im,hf,hΛ]

lemma rectangle_in_three_quarter_ball (T : ℝ) (z : ℂ)
    (hr0 : 0≤ z.re) (hr1 : z.re≤ 1) (hi : |z.im-T|≤ 1/2) :
    ‖z-center T‖≤ 3/4 := by
  have he : ‖z-center T‖^2=(z.re-1/2)^2+(z.im-T)^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [center]
    ring
  have hr : (z.re-1/2)^2≤ 1/4 := by
    nlinarith [mul_nonneg hr0 (sub_nonneg.mpr hr1)]
  have him : (z.im-T)^2≤ 1/4 := by
    have h := abs_le.mp hi
    nlinarith [mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr h.1)]
  nlinarith [norm_nonneg (z-center T)]

/-- A real-part certificate or a normalized imaginary-part certificate excludes a zero
away from the critical line; uniform approximation on the unit disk supplies both error bounds. -/
lemma nonzero_of_local_certificate (F P : ℂ → ℂ)
    (hF : Differentiable ℂ F) (hP : Differentiable ℂ P) (T : ℝ)
    (happrox : ∀ z, ‖z-center T‖≤ 1 → ‖F z-P z‖≤ 1/100)
    (hcritical : ∀ y : ℝ, (F (center y)-P (center y)).im=0)
    (z : ℂ) (hr0 : 0≤ z.re) (hr1 : z.re≤ 1) (hi : |z.im-T|≤ 1/2)
    (hneq : z.re≠1/2)
    (hcertificate : 1≤ |(P z).re| ∨ |z.re-1/2|≤ |(P z).im|) : F z≠0 := by
  have hz := rectangle_in_three_quarter_ball T z hr0 hr1 hi
  have hz1 : ‖z-center T‖≤ 1 := by linarith
  intro hzero
  rcases hcertificate with hreal | himag
  · have h := happrox z hz1
    rw [hzero,zero_sub,norm_neg] at h
    have hc := (Complex.abs_re_le_norm (P z)).trans h
    linarith
  · have h := imaginary_error_from_critical_reality (fun w => F w-P w) (hF.sub hP)
      T (1/100) happrox (fun y _ => hcritical y) z hz
    change |(F z - P z).im| ≤ 4 * (1 / 100) * |z.re - 1 / 2| at h
    rw [hzero,zero_sub,neg_im,abs_neg] at h
    have ha : 0 < |z.re-1/2| := abs_pos.mpr (sub_ne_zero.mpr hneq)
    linarith

end CertifiedLocalXi

end Height100Module24

section Height100Module25

open Complex MeasureTheory Set Finset
namespace CertifiedGlobalMoments
open _root_.CertifiedGlobalMoments
open CertifiedZetaQuadrature TaoZetaCertificate

noncomputable def scaledVariable (z : ℂ) : ℂ := (z-1/2)/128
noncomputable def polynomial (b : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∑ j ∈ range 256, (b j:ℂ)*(scaledVariable z)^(2*j)
noncomputable def xiPolynomial (b : ℕ → ℝ) (z : ℂ) : ℂ :=
  1/2+z*(z-1)/2*polynomial b z

lemma moment_scaled_integral (j : ℕ) :
    (_root_.CertifiedGlobalMoments.moment j:ℂ)=(64:ℂ)^(2*j)/((2*j).factorial:ℂ)*∫ t in Set.Ioi (1:ℝ), TaoZetaCertificate.outerIntegrand j t := by
  unfold _root_.CertifiedGlobalMoments.moment TaoZetaCertificate.outerIntegrand
  rw [← integral_complex_ofReal]
  have hc : ((64:ℂ)^(2*j)/((2*j).factorial:ℂ)) * (∫ t in Set.Ioi (1:ℝ), ((t ^ ((-3 / 4 : ℝ)) * Real.log t ^ (2 * j) * (evenKernel 0 t - 1) : ℝ) : ℂ)) = ∫ t in Set.Ioi (1:ℝ), ((64:ℂ)^(2*j)/((2*j).factorial:ℂ)) * ((t ^ ((-3 / 4 : ℝ)) * Real.log t ^ (2 * j) * (evenKernel 0 t - 1) : ℝ) : ℂ) := by
    exact (integral_const_mul (r := (64:ℂ)^(2*j)/((2*j).factorial:ℂ)) (f := fun t : ℝ => ((t ^ ((-3 / 4 : ℝ)) * Real.log t ^ (2 * j) * (evenKernel 0 t - 1) : ℝ) : ℂ)) (μ := volume.restrict (Set.Ioi (1:ℝ)))).symm
  rw [hc]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  unfold _root_.CertifiedZetaQuadrature.momentWeight
  push_cast
  rw [mul_pow]
  ring

lemma even_term (z : ℂ) (j : ℕ) :
    TaoZetaGlobal.taylorTerm z (2*j)=(_root_.CertifiedGlobalMoments.moment j:ℂ)*(scaledVariable z)^(2*j) := by
  rw [TaoZetaGlobal.taylorTerm,even_derivative_moment_folded,moment_scaled_integral]
  simp only [smul_eq_mul,scaledVariable,div_pow]
  rw [show (128:ℂ)=64*2 by norm_num,mul_pow]
  have hf : ((2*j).factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero (2*j)
  field_simp

lemma odd_term (z : ℂ) (j : ℕ) : TaoZetaGlobal.taylorTerm z (2*j+1)=0 := by
  unfold TaoZetaGlobal.taylorTerm
  rw [odd_taylor_derivative_zero]
  simp

lemma sum_even_odd (f : ℕ → ℂ) (N : ℕ) :
    (∑ n ∈ range (2*N), f n)=∑ j ∈ range N, (f (2*j)+f (2*j+1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2*(N+1)=2*N+1+1 by omega]
    simp only [sum_range_succ,ih]
    ring

lemma taylor_sum_eq (z : ℂ) :
    (∑ n ∈ range 512, TaoZetaGlobal.taylorTerm z n)=polynomial _root_.CertifiedGlobalMoments.moment z := by
  rw [show 512=2*256 by norm_num,sum_even_odd]
  simp_rw [even_term,odd_term,add_zero]
  rfl

lemma polynomial_entire (b : ℕ → ℝ) : Differentiable ℂ (polynomial b) := by
  unfold polynomial scaledVariable
  fun_prop

lemma xiPolynomial_entire (b : ℕ → ℝ) : Differentiable ℂ (xiPolynomial b) := by
  have h := polynomial_entire b
  unfold xiPolynomial
  fun_prop

lemma scaledVariable_norm (z : ℂ) (hz : ‖z-1/2‖≤ (213/2)) : ‖scaledVariable z‖≤ 213/256 := by
  rw [scaledVariable,norm_div]
  norm_num
  linarith

lemma polynomial_error (b : ℕ → ℝ) (ε : ℝ) (hε : 0≤ ε)
    (hb : ∀ j<256, |_root_.CertifiedGlobalMoments.moment j-b j|≤ ε) (z : ℂ) (hz : ‖z-1/2‖≤ (213/2)) :
    ‖polynomial _root_.CertifiedGlobalMoments.moment z-polynomial b z‖≤ 4*ε := by
  have hv := scaledVariable_norm z hz
  have hgeo := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ)≤ 45369/65536) (by norm_num : (45369/65536:ℝ)<1)
  have hs := sum_le_hasSum (range 256) (fun n _ => pow_nonneg (by norm_num : (0:ℝ)≤ 45369/65536) n) hgeo
  have he : polynomial _root_.CertifiedGlobalMoments.moment z-polynomial b z =
      ∑ j ∈ range 256, ((_root_.CertifiedGlobalMoments.moment j-b j:ℝ):ℂ)*(scaledVariable z)^(2*j) := by
    unfold polynomial
    simp_rw [ofReal_sub,sub_mul,sum_sub_distrib]
  rw [he]
  calc
    _ ≤  ∑ j ∈ range 256, ‖((_root_.CertifiedGlobalMoments.moment j-b j:ℝ):ℂ)*(scaledVariable z)^(2*j)‖ := norm_sum_le _ _
    _ ≤  ε*∑ j ∈ range 256, (45369/65536:ℝ)^j := by
      rw [mul_sum]
      apply sum_le_sum
      intro j hj
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_pow]
      have hp : ‖scaledVariable z‖^(2*j)≤ (45369/65536:ℝ)^j := by
        calc
          _ ≤  (213/256:ℝ)^(2*j) := pow_le_pow_left₀ (norm_nonneg _) hv _
          _ = _ := by rw [pow_mul]; norm_num
      exact mul_le_mul (hb j (mem_range.mp hj)) hp (by positivity) hε
    _ ≤  ε*(1-(45369/65536:ℝ))⁻¹ := mul_le_mul_of_nonneg_left hs hε
    _ ≤  4*ε := by norm_num; linarith

lemma completedZeta_error (b : ℕ → ℝ) (ε : ℝ) (hε : 0≤ ε)
    (hb : ∀ j<256, |_root_.CertifiedGlobalMoments.moment j-b j|≤ ε) (z : ℂ) (hz : ‖z-1/2‖≤ (213/2)) :
    ‖completedRiemannZeta₀ z-polynomial b z‖≤ 166/10^45+4*ε := by
  have ht := TaoZetaGlobal.norm_taylor_remainder_512 z hz
  rw [taylor_sum_eq] at ht
  have hp := polynomial_error b ε hε hb z hz
  have he : completedRiemannZeta₀ z-polynomial b z =
      (completedRiemannZeta₀ z-polynomial _root_.CertifiedGlobalMoments.moment z)+(polynomial _root_.CertifiedGlobalMoments.moment z-polynomial b z) := by ring
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add ht hp)

lemma xi_error (b : ℕ → ℝ)
    (hb : ∀ j<256, |_root_.CertifiedGlobalMoments.moment j-b j|≤ 1/10^46) (z : ℂ) (hz : ‖z-1/2‖≤ (213/2)) :
    ‖CertifiedLocalXi.xi z-xiPolynomial b z‖≤ 1/10^39 := by
  have h0 : ‖z‖≤ 107 := by
    have h := norm_add_le (z-(1/2:ℂ)) (1/2:ℂ)
    rw [sub_add_cancel] at h
    norm_num at h
    linarith
  have h1 : ‖z-1‖≤ 107 := by
    have h := norm_sub_le (z-(1/2:ℂ)) (1/2:ℂ)
    rw [show z-(1/2:ℂ)-1/2=z-1 by ring] at h
    norm_num at h
    linarith
  have hp : ‖z*(z-1)/2‖≤ 6000 := by
    rw [norm_div,norm_mul]
    norm_num
    nlinarith [norm_nonneg z,norm_nonneg (z-1),mul_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr h1)]
  have he : CertifiedLocalXi.xi z-xiPolynomial b z=
      (z*(z-1)/2)*(completedRiemannZeta₀ z-polynomial b z) := by
    unfold CertifiedLocalXi.xi xiPolynomial
    ring
  rw [he,norm_mul]
  have hc := completedZeta_error b (1/10^46) (by positivity) hb z hz
  calc
    _ ≤  6000*((166/10^45)+4*(1/10^46:ℝ)) := mul_le_mul hp hc (norm_nonneg _) (by norm_num)
    _ ≤  _ := by norm_num

lemma local_coefficient_error (b : ℕ → ℝ)
    (hb : ∀ j<256, |_root_.CertifiedGlobalMoments.moment j-b j|≤ 1/10^46) (T : ℝ) (hT : |T|≤ (211/2)) (n : ℕ) :
    ‖RH106Proof.RH1000Analytic.CertifiedTaylorQuadrature.coefficient CertifiedLocalXi.xi (CertifiedLocalXi.center T) n-
      RH106Proof.RH1000Analytic.CertifiedTaylorQuadrature.coefficient (xiPolynomial b) (CertifiedLocalXi.center T) n‖≤ 1/10^39 := by
  have hs : ∀ z ∈ Metric.sphere (CertifiedLocalXi.center T) (1:ℝ),
      ‖CertifiedLocalXi.xi z-xiPolynomial b z‖≤ 1/10^39 := by
    intro z hz
    apply xi_error b hb
    have h := norm_add_le (z-CertifiedLocalXi.center T) (CertifiedLocalXi.center T-(1/2:ℂ))
    rw [sub_add_sub_cancel,mem_sphere_iff_norm.mp hz] at h
    have hc : ‖CertifiedLocalXi.center T-(1/2:ℂ)‖=|T| := by
      simp [CertifiedLocalXi.center,Real.norm_eq_abs]
    rw [hc] at h
    linarith
  have h := CertifiedComplexTaylor.coefficient_error CertifiedLocalXi.xi (xiPolynomial b)
    CertifiedLocalXi.xi_entire (xiPolynomial_entire b) (CertifiedLocalXi.center T) 1 (1/10^39)
    (by norm_num) hs n
  simpa using h

end CertifiedGlobalMoments

end Height100Module25

section Height100Module26

open Complex Finset
namespace CertifiedEvenPolynomial

end CertifiedEvenPolynomial

end Height100Module26

section Height100Module27

open Complex Metric Set
namespace CertifiedLocalXi

end CertifiedLocalXi

end Height100Module27

section Height100Module28

open Complex Metric
open scoped ComplexConjugate
namespace CertifiedLocalXi

end CertifiedLocalXi

end Height100Module28

section Height100Module29

open Complex Finset
namespace CertifiedLocalXi

noncomputable def rotatedVariable (T : ℝ) (z : ℂ) : ℂ := -I*(z-center T)
noncomputable def rotatedPolynomial (b : ℕ → ℝ) (T : ℝ) (z : ℂ) : ℂ :=
  ∑ n ∈ range 40, (b n : ℂ)*rotatedVariable T z^n

lemma rotatedVariable_center (T y : ℝ) : rotatedVariable T (center y)=(y-T:ℝ) := by
  apply Complex.ext <;> simp [rotatedVariable,center,mul_re,mul_im]
lemma rotatedPolynomial_critical_real (b : ℕ → ℝ) (T y : ℝ) :
    (rotatedPolynomial b T (center y)).im=0 := by
  have he : rotatedPolynomial b T (center y) =
      ((∑ n ∈ range 40, b n*(y-T)^n : ℝ):ℂ) := by
    simp only [rotatedPolynomial,rotatedVariable_center,ofReal_sum,ofReal_mul,ofReal_pow]
  rw [he]
  exact Complex.ofReal_im _

lemma rotatedVariable_norm (T : ℝ) (z : ℂ) :
    ‖rotatedVariable T z‖=‖z-center T‖ := by
  simp [rotatedVariable]

lemma scaled_taylor_rotated (S T : ℝ) (z : ℂ) :
    (S:ℂ)*CertifiedComplexTaylor.polynomial xi (center T) 40 z=
      ∑ n ∈ range 40,
        ((S:ℂ)*RH106Proof.RH1000Analytic.CertifiedTaylorQuadrature.coefficient xi (center T) n*I^n)*
          rotatedVariable T z^n := by
  unfold CertifiedComplexTaylor.polynomial
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have he : I*rotatedVariable T z=z-center T := by
    simp [rotatedVariable,← mul_assoc]
  rw [mul_assoc,← mul_pow,he]
  ring

lemma rounded_polynomial_error (S T : ℝ) (b : ℕ → ℝ)
    (hb : ∀ n<40,
      ‖(S:ℂ)*RH106Proof.RH1000Analytic.CertifiedTaylorQuadrature.coefficient xi (center T) n*I^n-(b n:ℂ)‖
        ≤ 2/10^4)
    (z : ℂ) (hz : ‖z-center T‖≤ 1) :
    ‖(S:ℂ)*CertifiedComplexTaylor.polynomial xi (center T) 40 z-
      rotatedPolynomial b T z‖≤ 40*(2/10^4) := by
  rw [scaled_taylor_rotated]
  unfold rotatedPolynomial
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤  ∑ n ∈ range 40,
      ‖((S:ℂ)*RH106Proof.RH1000Analytic.CertifiedTaylorQuadrature.coefficient xi (center T) n*I^n-(b n:ℂ))*
        rotatedVariable T z^n‖ := by
      simpa only [sub_mul] using
        (norm_sum_le (s:=range 40) (f:=fun n =>
          ((S:ℂ)*RH106Proof.RH1000Analytic.CertifiedTaylorQuadrature.coefficient xi (center T) n*I^n)*
            rotatedVariable T z^n-(b n:ℂ)*rotatedVariable T z^n))
    _ ≤  ∑ _n ∈ range 40, (2/10^4:ℝ) := by
      apply Finset.sum_le_sum
      intro n hn
      rw [norm_mul,norm_pow]
      have hp : ‖rotatedVariable T z‖^n≤ 1 := by
        apply pow_le_one₀ (norm_nonneg _)
        simpa only [rotatedVariable_norm] using hz
      calc
        _ ≤  (2/10^4:ℝ)*1 := mul_le_mul (hb n (mem_range.mp hn)) hp
          (by positivity) (by positivity)
        _ = _ := by ring
    _ = _ := by norm_num

end CertifiedLocalXi

end Height100Module29

section Height100Module30

open Complex Finset
namespace CertifiedLocalXi

lemma xi_nonzero_implies_zeta {s : ℂ} (h0 : 0< s.re) (h1 : s.re<1)
    (hXi : xi s≠0) : riemannZeta s≠0 := by
  have hs0 : s≠0 := fun h => by simp [h] at h0
  have hs1 : s≠1 := fun h => by simp [h] at h1
  have h1s : (1:ℂ)-s≠0 := sub_ne_zero.mpr hs1.symm
  rw [riemannZeta_def_of_ne_zero hs0]
  intro hz
  rcases div_eq_zero_iff.mp hz with hz | hz
  · apply hXi
    have hh := completedRiemannZeta_eq s
    rw [hz] at hh
    have hsum : completedRiemannZeta₀ s=1/s+1/(1-s) := by linear_combination -hh
    unfold xi
    rw [hsum]
    field_simp
    ring
  · exact Complex.Gammaℝ_ne_zero_of_re_pos h0 hz

end CertifiedLocalXi

end Height100Module30

section Height100Module31

open Complex Finset
namespace CertifiedPolynomialTranslation
open RH1000Analytic.CertifiedTaylorQuadrature

lemma coefficient_affine (f : ℂ → ℂ) (hf : Differentiable ℂ f) (c a : ℂ) (n : ℕ) :
    coefficient (fun z => f (c+a*z)) 0 n=a^n*coefficient f c n := by
  have hg : Differentiable ℂ (fun z => f (c+z)) := by fun_prop
  unfold coefficient
  rw [iteratedDeriv_comp_const_mul hg.contDiff,iteratedDeriv_comp_const_add]
  simp only [mul_zero,add_zero]
  ring

lemma coefficient_power (m n : ℕ) (c : ℂ) :
    coefficient (fun z : ℂ => z^m) c n=(m.choose n:ℂ)*c^(m-n) := by
  unfold coefficient
  rw [iteratedDeriv_pow,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  have hn : (n.factorial:ℂ)≠0 := by exact_mod_cast n.factorial_ne_zero
  field_simp

end CertifiedPolynomialTranslation

end Height100Module31

section Height100Module32

open Complex Finset
namespace CertifiedPolynomialTranslation
open RH1000Analytic.CertifiedTaylorQuadrature CertifiedGlobalMoments

noncomputable def criticalMomentCoefficient (b : ℕ → ℝ) (j : ℕ) : ℝ :=
  b j*(-1)^j/(128:ℝ)^(2*j)

noncomputable def criticalXiPolynomial (b : ℕ → ℝ) (z : ℂ) : ℂ :=
  1/2-∑ j ∈ range 256, (criticalMomentCoefficient b j:ℂ)*(z^(2*j+2)/2+z^(2*j)/8)

lemma scaledVariable_critical (z : ℂ) : scaledVariable (1/2+I*z)=I*(z/128) := by
  unfold scaledVariable
  ring

lemma even_I_power (j : ℕ) : I^(2*j)=(-1:ℂ)^j := by rw [pow_mul,I_sq]

lemma global_critical_identity (b : ℕ → ℝ) (z : ℂ) :
    xiPolynomial b (1/2+I*z)=criticalXiPolynomial b z := by
  have hf : (1/2+I*z)*(1/2+I*z-1)/2=-(z^2/2+1/8) := by
    ring_nf
    rw [I_sq]
    ring
  unfold xiPolynomial criticalXiPolynomial CertifiedGlobalMoments.polynomial
  rw [hf,mul_sum,sub_eq_add_neg,←sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [scaledVariable_critical,mul_pow,even_I_power,div_pow]
  unfold criticalMomentCoefficient
  push_cast
  rw [pow_add]
  ring

lemma coefficient_const (a c : ℂ) (n : ℕ) :
    coefficient (fun _ : ℂ => a) c n=if n=0 then a else 0 := by
  unfold coefficient
  rw [iteratedDeriv_const]
  by_cases hn : n=0 <;> simp [hn]

noncomputable def localGlobalCoefficient (b : ℕ → ℝ) (T : ℝ) (n : ℕ) : ℝ :=
  (if n=0 then 1/2 else 0)-∑ j ∈ range 256, criticalMomentCoefficient b j*
    ((Nat.choose (2*j+2) n:ℝ)*T^(2*j+2-n)/2+(Nat.choose (2*j) n:ℝ)*T^(2*j-n)/8)

lemma coefficient_criticalXi (b : ℕ → ℝ) (T : ℝ) (n : ℕ) :
    coefficient (criticalXiPolynomial b) T n=(localGlobalCoefficient b T n:ℂ) := by
  have hf : ∀ j : ℕ, Differentiable ℂ (fun z : ℂ =>
      (criticalMomentCoefficient b j:ℂ)*(z^(2*j+2)/2+z^(2*j)/8)) := by intro j; fun_prop
  unfold criticalXiPolynomial coefficient
  rw [iteratedDeriv_fun_sub (by fun_prop) (by fun_prop),sub_div,
    iteratedDeriv_fun_sum (fun j _ => (hf j).contDiff.contDiffAt),sum_div]
  change coefficient (fun _ : ℂ => 1/2) T n-
    (∑ j ∈ range 256,
      coefficient (fun z : ℂ => (criticalMomentCoefficient b j:ℂ)*
        (z^(2*j+2)/2+z^(2*j)/8)) T n)=(localGlobalCoefficient b T n:ℂ)
  rw [coefficient_const]
  unfold localGlobalCoefficient
  push_cast
  apply congrArg₂ (· - ·)
  · split_ifs <;> norm_num
  · apply sum_congr rfl
    intro j hj
    unfold coefficient
    rw [iteratedDeriv_const_mul_field,iteratedDeriv_fun_add (by fun_prop) (by fun_prop),
      iteratedDeriv_div_const,iteratedDeriv_div_const]
    have h0 := coefficient_power (2*j+2) n (T:ℂ)
    have h1 := coefficient_power (2*j) n (T:ℂ)
    unfold coefficient at h0 h1
    calc
      _ = (criticalMomentCoefficient b j:ℂ)*
        ((iteratedDeriv n (fun z : ℂ => z^(2*j+2)) T/(n.factorial:ℂ))/2+
          (iteratedDeriv n (fun z : ℂ => z^(2*j)) T/(n.factorial:ℂ))/8) := by ring
      _ = _ := by rw [h0,h1]

lemma global_rotated_coefficient (b : ℕ → ℝ) (T : ℝ) (n : ℕ) :
    coefficient (xiPolynomial b) (CertifiedLocalXi.center T) n*I^n=
      (localGlobalCoefficient b T n:ℂ) := by
  have he : (fun z : ℂ => xiPolynomial b (CertifiedLocalXi.center T+I*z))=
      (fun z : ℂ => criticalXiPolynomial b ((T:ℂ)+z)) := by
    funext z
    rw [←global_critical_identity]
    congr 1
    unfold CertifiedLocalXi.center
    ring
  have hh := congrArg (fun F : ℂ → ℂ => coefficient F 0 n) he
  change coefficient (fun z => xiPolynomial b (CertifiedLocalXi.center T + I * z)) 0 n = coefficient (fun z => criticalXiPolynomial b (↑T + z)) 0 n at hh
  rw [coefficient_affine _ (xiPolynomial_entire b)] at hh
  unfold coefficient at hh
  rw [iteratedDeriv_comp_const_add] at hh
  simp only [add_zero] at hh
  change I^n*coefficient (xiPolynomial b) (CertifiedLocalXi.center T) n=
    coefficient (criticalXiPolynomial b) T n at hh
  rw [coefficient_criticalXi] at hh
  simpa only [mul_comm] using hh

lemma global_rotated_error (global : ℕ → ℝ) (S T v ε : ℝ) (n : ℕ)
    (h : |S*localGlobalCoefficient global T n-v|≤ ε) :
    ‖(S:ℂ)*coefficient (xiPolynomial global) (CertifiedLocalXi.center T) n*I^n-(v:ℂ)‖≤ ε := by
  rw [mul_assoc,global_rotated_coefficient,←ofReal_mul,←ofReal_sub,norm_real,Real.norm_eq_abs]
  exact h

end CertifiedPolynomialTranslation

end Height100Module32

section Height100Module33

set_option maxRecDepth 10000
set_option exponentiation.threshold 1024

namespace CertifiedDenseGlobalPolynomial
open Complex Finset CertifiedPolynomialTranslation

end CertifiedDenseGlobalPolynomial

end Height100Module33

section Height100Module34

set_option autoImplicit false
open Finset
open scoped BigOperators

namespace CertifiedFixedPoint

end CertifiedFixedPoint

end Height100Module34

section Height100Module35

set_option autoImplicit false
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024
namespace CertifiedFixedPoint

end CertifiedFixedPoint

end Height100Module35

section Height100Module36

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

namespace CertifiedThetaPoints
open CertifiedFixedPoint

end CertifiedThetaPoints

end Height100Module36

section Height100Module37

set_option autoImplicit false
set_option maxHeartbeats 0
open Finset
open scoped BigOperators

namespace CertifiedHighPrecisionPi

end CertifiedHighPrecisionPi

end Height100Module37

section Height100Module38

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1024
set_option Elab.async false

namespace CertifiedHighPrecisionPi

end CertifiedHighPrecisionPi

end Height100Module38

section Height100Module39

set_option autoImplicit false
set_option maxHeartbeats 0
namespace CertifiedFixedPoint

end CertifiedFixedPoint

end Height100Module39

section Height100Module40

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 1024

namespace CertifiedThetaPoints
open CertifiedFixedPoint CertifiedHighPrecisionPi

end CertifiedThetaPoints

end Height100Module40

section Height100Module41

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

namespace CertifiedThetaPoints
open CertifiedFixedPoint

end CertifiedThetaPoints

end Height100Module41

section Height100Module42

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace CertifiedThetaCandidates
open CertifiedThetaPoints CertifiedFixedPoint

end CertifiedThetaCandidates

end Height100Module42

section Height100Module43

namespace CertifiedStreamingODE
open CertifiedSignedODEConvolution

end CertifiedStreamingODE

end Height100Module43

section Height100Module44

set_option autoImplicit false
set_option maxHeartbeats 0
namespace CertifiedJetRecords
open CertifiedThetaCandidates CertifiedThetaPoints CertifiedFixedPoint
open CertifiedListODEVectors CertifiedPackedConvolution CertifiedStreamingODE

end CertifiedJetRecords

end Height100Module44

section Height100Module45
namespace CertifiedJetRecords
end CertifiedJetRecords
end Height100Module45

section Height100Module46

end Height100Module46

section Height100Module47

namespace CertifiedJetRecords

end CertifiedJetRecords

end Height100Module47

section Height100Module48

set_option autoImplicit false
namespace CertifiedJetRecords
open CertifiedFixedPoint CertifiedThetaPoints CertifiedSignedODEConvolution
open CertifiedListODEVectors CertifiedStreamingODE CertifiedIntegerExponentialJets

end CertifiedJetRecords

end Height100Module48

section Height100Module49

set_option autoImplicit false
namespace CertifiedFixedPoint

end CertifiedFixedPoint

end Height100Module49

section Height100Module50

open Complex Metric Real
namespace CertifiedZetaQuadrature
open _root_.CertifiedZetaQuadrature

end CertifiedZetaQuadrature

end Height100Module50

section Height100Module51

open Complex Metric Finset
namespace CertifiedZetaQuadrature
open _root_.CertifiedZetaQuadrature
set_option exponentiation.threshold 512
open RH1000Analytic.CertifiedTaylorQuadrature CertifiedMomentConvolution

end CertifiedZetaQuadrature

end Height100Module51

section Height100Module52

open Complex Finset
namespace CertifiedZetaQuadrature
open _root_.CertifiedZetaQuadrature
open RH1000Analytic.CertifiedTaylorQuadrature CertifiedMomentConvolution CertifiedExponentialJets

end CertifiedZetaQuadrature

end Height100Module52

section Height100Module53

open Complex Finset
namespace CertifiedJetRecords
open CertifiedFixedPoint CertifiedThetaPoints CertifiedIntegerExponentialJets
open CertifiedZetaQuadrature CertifiedMomentConvolution CertifiedTaylorQuadrature

end CertifiedJetRecords

end Height100Module53

section Height100Module54

open Complex Finset
namespace CertifiedMomentConvolution
open RH1000Analytic.CertifiedTaylorQuadrature

end CertifiedMomentConvolution

end Height100Module54

section Height100Module55

open Complex Finset
namespace CertifiedMomentConvolution
open RH1000Analytic.CertifiedTaylorQuadrature

set_option exponentiation.threshold 512

end CertifiedMomentConvolution

end Height100Module55

section Height100Module56

open Complex Metric Finset MeasureTheory
namespace CertifiedZetaQuadrature
open _root_.CertifiedZetaQuadrature

end CertifiedZetaQuadrature

end Height100Module56

section Height100Module57

open Complex Metric Finset MeasureTheory
namespace CertifiedZetaQuadrature
open _root_.CertifiedZetaQuadrature

end CertifiedZetaQuadrature

end Height100Module57

section Height100Module58
open Complex Metric MeasureTheory
namespace CertifiedZetaQuadrature
open _root_.CertifiedZetaQuadrature
end CertifiedZetaQuadrature

end Height100Module58

section Height100Module59

open Complex MeasureTheory Finset
namespace CertifiedGlobalQuadrature
open CertifiedZetaQuadrature CertifiedTaylorQuadrature

end CertifiedGlobalQuadrature

end Height100Module59

section Height100Module60

open Complex Finset
namespace CertifiedZetaQuadrature
open _root_.CertifiedZetaQuadrature
open CertifiedMomentConvolution CertifiedTaylorQuadrature

end CertifiedZetaQuadrature

end Height100Module60

section Height100Module61

open Complex Metric Finset
namespace CertifiedZetaQuadrature
open _root_.CertifiedZetaQuadrature
open RH1000Analytic.CertifiedTaylorQuadrature CertifiedMomentConvolution
set_option exponentiation.threshold 1024

end CertifiedZetaQuadrature

end Height100Module61

section Height100Module62

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
open Finset Complex
open scoped BigOperators

namespace CertifiedGlobalJetCenters
open CertifiedJetRecords CertifiedThetaPoints CertifiedFixedPoint
open CertifiedMomentConvolution CertifiedZetaQuadrature

end CertifiedGlobalJetCenters

end Height100Module62

section Height100Module63

set_option autoImplicit false
open Finset
open scoped BigOperators
namespace CertifiedPackedCorrelation
open CertifiedSignedODEConvolution CertifiedListODEVectors CertifiedPackedConvolution

end CertifiedPackedCorrelation

end Height100Module63

section Height100Module64

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace CertifiedMomentWeights
open CertifiedMomentConvolution

end CertifiedMomentWeights

end Height100Module64

section Height100Module65

namespace CertifiedExponentialIntegerSequence

end CertifiedExponentialIntegerSequence

end Height100Module65

section Height100Module66

set_option autoImplicit false
set_option maxHeartbeats 0
open Complex Finset
open scoped BigOperators
namespace CertifiedMomentArithmetic
open CertifiedFixedPoint CertifiedExponentialIntegerSequence
open CertifiedMomentConvolution

end CertifiedMomentArithmetic

end Height100Module66

section Height100Module67

set_option autoImplicit false
namespace CertifiedPackedExtraction
open CertifiedSignedODEConvolution

end CertifiedPackedExtraction

end Height100Module67

section Height100Module68

set_option autoImplicit false
set_option maxHeartbeats 0
namespace CertifiedMomentRecords
open CertifiedGlobalJetCenters CertifiedThetaCandidates CertifiedThetaPoints
open CertifiedJetRecords CertifiedFixedPoint CertifiedPackedConvolution
open CertifiedMomentArithmetic CertifiedListODEVectors CertifiedPackedExtraction

end CertifiedMomentRecords

end Height100Module68

section Height100Module69

namespace CertifiedExponentialSequenceCheck
open CertifiedExponentialIntegerSequence

end CertifiedExponentialSequenceCheck

end Height100Module69

section Height100Module70

namespace CertifiedPackedExponentialSequence
open CertifiedPackedConvolution CertifiedExponentialSequenceCheck

end CertifiedPackedExponentialSequence

end Height100Module70

section Height100Module71

namespace CertifiedChunkedExponentialSequence
open CertifiedPackedConvolution CertifiedPackedExponentialSequence

end CertifiedChunkedExponentialSequence

end Height100Module71

section Height100Module72

namespace CertifiedChunkedEncoding
open CertifiedPackedConvolution CertifiedPackedExponentialSequence
open CertifiedChunkedExponentialSequence

end CertifiedChunkedEncoding

end Height100Module72

section Height100Module73

set_option autoImplicit false
set_option maxHeartbeats 0
namespace CertifiedMomentSequenceCache
open CertifiedMomentRecords CertifiedMomentArithmetic CertifiedPackedConvolution
open CertifiedExponentialIntegerSequence CertifiedExponentialSequenceCheck
open CertifiedChunkedEncoding CertifiedListODEVectors CertifiedPackedExtraction

end CertifiedMomentSequenceCache

end Height100Module73

section Height100Module76

end Height100Module76

section Height100Module77
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace CertifiedLocalCandidates

end CertifiedLocalCandidates

end Height100Module77

section Height100Module78

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
set_option exponentiation.threshold 20000

namespace CertifiedGlobalTranslation
open CertifiedMomentRecords CertifiedPackedHorner CertifiedSignedODEConvolution
open CertifiedPackedExtraction CertifiedListODEVectors

end CertifiedGlobalTranslation

end Height100Module78

section Height100Module79

open Finset
namespace CertifiedPolynomialTranslation

end CertifiedPolynomialTranslation

end Height100Module79

section Height100Module80

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
set_option exponentiation.threshold 20000
namespace CertifiedTranslationConvolution
open CertifiedGlobalTranslation CertifiedPackedConvolution CertifiedListODEVectors
open CertifiedExponentialIntegerSequence CertifiedPackedExtraction

end CertifiedTranslationConvolution

end Height100Module80

section Height100Module81

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace CertifiedPackedTranslation
open CertifiedTranslationConvolution CertifiedGlobalTranslation
open CertifiedPackedConvolution CertifiedPackedExtraction CertifiedExponentialIntegerSequence

end CertifiedPackedTranslation

end Height100Module81

section Height100Module82

set_option autoImplicit false
set_option maxHeartbeats 0
namespace CertifiedLiteralTranslation
open CertifiedTranslationConvolution CertifiedGlobalTranslation
open CertifiedPackedConvolution CertifiedPackedExtraction CertifiedExponentialIntegerSequence

end CertifiedLiteralTranslation

end Height100Module82

section Height100Module83
namespace CertifiedLiteralTranslation
end CertifiedLiteralTranslation
end Height100Module83

section Height100Module84

namespace CertifiedExponentialSequenceBound
open CertifiedExponentialSequenceCheck CertifiedPackedExponentialSequence
open CertifiedPackedConvolution
set_option maxRecDepth 100000
set_option exponentiation.threshold 8192

end CertifiedExponentialSequenceBound

end Height100Module84

section Height100Module85

set_option autoImplicit false
open Complex Finset
namespace CertifiedPackedHorner
open RH1000Analytic.CertifiedTaylorQuadrature CertifiedPolynomialTranslation

end CertifiedPackedHorner

namespace CertifiedPackedHorner
open RH1000Analytic.CertifiedTaylorQuadrature
end CertifiedPackedHorner

namespace CertifiedPackedHorner
open RH1000Analytic.CertifiedTaylorQuadrature
end CertifiedPackedHorner

namespace CertifiedPackedHorner
open RH1000Analytic.CertifiedTaylorQuadrature CertifiedPolynomialTranslation

end CertifiedPackedHorner

end Height100Module85

section Height100Module86

set_option autoImplicit false
open Finset Complex
namespace CertifiedTranslationAlgebra
open CertifiedPolynomialTranslation CertifiedPackedHorner CertifiedListODEVectors
open CertifiedPackedCorrelation CertifiedPackedConvolution CertifiedSignedODEConvolution

end CertifiedTranslationAlgebra

namespace CertifiedTranslationAlgebra
open CertifiedPackedConvolution CertifiedSignedODEConvolution

end CertifiedTranslationAlgebra

end Height100Module86

section Height100Module87

set_option autoImplicit false
set_option maxHeartbeats 0
open Finset Complex
namespace CertifiedMomentRecords
open CertifiedPackedCorrelation CertifiedMomentArithmetic CertifiedMomentConvolution
open CertifiedListODEVectors CertifiedPackedExtraction CertifiedSignedODEConvolution
open CertifiedGlobalJetCenters CertifiedFixedPoint CertifiedPackedConvolution

end CertifiedMomentRecords

end Height100Module87

section Height100Module88

set_option autoImplicit false
namespace CertifiedIntegerRounding

end CertifiedIntegerRounding

end Height100Module88

section Height100Module89
namespace CertifiedGlobalMomentEnclosure
end CertifiedGlobalMomentEnclosure
end Height100Module89

section Height100Module90

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
open Complex Finset
namespace CertifiedGlobalTranslation
open CertifiedPackedHorner CertifiedListODEVectors CertifiedPackedExtraction
open CertifiedSignedODEConvolution CertifiedTaylorQuadrature CertifiedPolynomialTranslation

end CertifiedGlobalTranslation

end Height100Module90

section Height100Module91

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
open Complex Finset
namespace CertifiedPackedTranslation
open CertifiedTranslationConvolution CertifiedGlobalTranslation
open CertifiedPackedConvolution CertifiedListODEVectors CertifiedPackedExtraction
open CertifiedSignedODEConvolution CertifiedTranslationAlgebra CertifiedPackedExponentialSequence

end CertifiedPackedTranslation

end Height100Module91

section Height100Module92

namespace CertifiedPackedTranslation
open CertifiedTranslationConvolution CertifiedGlobalTranslation CertifiedPolynomialTranslation

end CertifiedPackedTranslation

end Height100Module92

section Height100Module93

set_option autoImplicit false
set_option exponentiation.threshold 8192
namespace CertifiedLiteralTranslation
open CertifiedTranslationConvolution CertifiedGlobalTranslation
open CertifiedPackedConvolution CertifiedPackedExtraction

end CertifiedLiteralTranslation

end Height100Module93

section Height100Module94

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TaoZetaPoly

end TaoZetaPoly

end Height100Module94

section Height100Module95

namespace CertifiedLocalPolynomial
open TaoZetaPoly Complex Finset CertifiedLocalXi

end CertifiedLocalPolynomial

end Height100Module95

section Height100Module96

namespace CertifiedIntegerLocalPolynomial
open Complex Finset

end CertifiedIntegerLocalPolynomial

end Height100Module96

section Height100Module97

open Finset Polynomial
open scoped unitInterval
set_option autoImplicit false

namespace TaoZetaNumerics

lemma bernstein_lower_bound (n : ℕ) (c : Fin (n + 1) → ℝ) (L : ℝ)
    (hc : ∀ i, L ≤  c i) (x : I) :
    L ≤  ∑ i : Fin (n + 1), c i * bernstein n i x := by
  calc
    L = ∑ i : Fin (n + 1), L * bernstein n i x := by
      rw [← Finset.mul_sum, bernstein.probability, mul_one]
    _ ≤  ∑ i : Fin (n + 1), c i * bernstein n i x := by
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hc i) bernstein_nonneg

lemma bernstein_lower_bound_two (m n : ℕ) (c : Fin (m + 1) → Fin (n + 1) → ℝ)
    (L : ℝ) (hc : ∀ i j, L ≤  c i j) (x y : I) :
    L ≤  ∑ i : Fin (m + 1), ∑ j : Fin (n + 1),
      c i j * bernstein m i x * bernstein n j y := by
  have h := bernstein_lower_bound m
    (fun i => ∑ j : Fin (n + 1), c i j * bernstein n j y) L
    (fun i => bernstein_lower_bound n (c i) L (hc i) y) x
  convert h using 1
  apply sum_congr rfl
  intro i _
  rw [Finset.sum_mul]
  apply sum_congr rfl
  intro j _
  ring

end TaoZetaNumerics

end Height100Module97

section Height100Module98

open Finset
open scoped unitInterval
set_option autoImplicit false
set_option maxHeartbeats 0

namespace TaoZetaNumerics

noncomputable def bernsteinValue (n i : ℕ) (x : ℝ) : ℝ :=
  (n.choose i : ℝ) * x ^ i * (1 - x) ^ (n - i)

lemma monomial_bernstein (n j : ℕ) (hj : j ≤  n) (x : ℝ) :
    x ^ j = ∑ i ∈ range (n + 1),
      ((i.choose j : ℝ) / n.choose j) * bernsteinValue n i x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
  have hnz : ((j + m).choose j : ℝ) ≠ 0 := by
    exact_mod_cast Nat.choose_ne_zero (Nat.le_add_right j m)
  have hsum0 : (∑ i ∈ range j,
      ((i.choose j : ℝ) / (j + m).choose j) * bernsteinValue (j + m) i x) = 0 := by
    apply sum_eq_zero
    intro i hi
    simp [Nat.choose_eq_zero_of_lt (mem_range.mp hi)]
  have hshift : j + m + 1 = j + (m + 1) := by omega
  rw [hshift, Finset.sum_range_add, hsum0, zero_add]
  have hterm (i : ℕ) :
      (((j + i).choose j : ℝ) / (j + m).choose j) * bernsteinValue (j + m) (j + i) x =
        (m.choose i : ℝ) * x ^ (j + i) * (1 - x) ^ (m - i) := by
    have hc : ((j + m).choose (j + i) : ℝ) * ((j + i).choose j : ℝ) =
        ((j + m).choose j : ℝ) * (m.choose i : ℝ) := by
      exact_mod_cast (by simpa only [Nat.add_sub_cancel_left] using
        (Nat.choose_mul (n := j + m) (Nat.le_add_right j i)))
    have hcoef : (((j + i).choose j : ℝ) / (j + m).choose j) *
        ((j + m).choose (j + i) : ℝ) = (m.choose i : ℝ) := by
      field_simp
      nlinarith [hc]
    unfold bernsteinValue
    have hsub : j + m - (j + i) = m - i := by omega
    rw [hsub, ← mul_assoc, ← mul_assoc, hcoef]
  simp_rw [hterm]
  calc
    x ^ j = x ^ j * (x + (1 - x)) ^ m := by simp
    _ = ∑ i ∈ range (m + 1), (m.choose i : ℝ) * x ^ (j + i) * (1 - x) ^ (m - i) := by
      rw [add_pow, Finset.mul_sum]
      apply sum_congr rfl
      intro i _
      rw [pow_add]
      ring

noncomputable def chooseFast (n k : ℕ) : ℕ :=
  if k ≤  n then n.factorial / (k.factorial * (n - k).factorial) else 0

lemma chooseFast_eq (n k : ℕ) : chooseFast n k = n.choose k := by
  by_cases h : k ≤  n
  · simp only [chooseFast, if_pos h, Nat.choose_eq_factorial_div_factorial h]
  · simp only [chooseFast, if_neg h, Nat.choose_eq_zero_of_lt (lt_of_not_ge h)]

noncomputable def bernsteinTransform (n : ℕ) (a : Fin (n + 1) → ℚ) (i : Fin (n + 1)) : ℚ :=
  ∑ j : Fin (n + 1), a j * (chooseFast i j : ℚ) / chooseFast n j

lemma bernsteinTransform_sound (n : ℕ) (a : Fin (n + 1) → ℚ) (x : I) :
    (∑ j : Fin (n + 1), (a j : ℝ) * (x : ℝ) ^ (j : ℕ)) =
      ∑ i : Fin (n + 1), (bernsteinTransform n a i : ℝ) * bernstein n i x := by
  have hm (j : Fin (n + 1)) : (x : ℝ) ^ (j : ℕ) =
      ∑ i : Fin (n + 1), ((i.val.choose j : ℝ) / n.choose j) * bernstein n i x := by
    simpa only [Finset.sum_range, bernstein_apply, bernsteinValue] using
      monomial_bernstein n j (Nat.le_of_lt_succ j.isLt) x
  simp_rw [hm, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  simp only [bernsteinTransform, Rat.cast_sum, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast,
    chooseFast_eq, Finset.sum_mul]
  apply sum_congr rfl
  intro j _
  ring

end TaoZetaNumerics

end Height100Module98

section Height100Module99

namespace CertifiedLocalPolynomial
open TaoZetaPoly Complex Finset TaoZetaNumerics
open scoped unitInterval


lemma bivariate_bernstein_identity (m n : ℕ)
    (a row result : Fin (m+1) → Fin (n+1) → ℚ)
    (hr : ∀ i, row i=bernsteinTransform n (a i))
    (hc : ∀ j, (fun i => result i j)=bernsteinTransform m (fun i => row i j))
    (x y : I) :
    bivariatePowerValue m n a x y=
      ∑ i : Fin (m+1), ∑ j : Fin (n+1),
        (result i j:ℝ)*bernstein m i x*bernstein n j y := by
  have hrow (i : Fin (m+1)) := bernsteinTransform_sound n (a i) y
  simp only [←hr] at hrow
  have hcol (j : Fin (n+1)) := bernsteinTransform_sound m (fun i => row i j) x
  simp only [←hc] at hcol
  unfold bivariatePowerValue
  calc
    _ = ∑ i : Fin (m+1), (x:ℝ)^(i:ℕ)*
        (∑ j : Fin (n+1), (a i j:ℝ)*(y:ℝ)^(j:ℕ)) := by
      apply sum_congr rfl
      intro i _
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    _ = ∑ j : Fin (n+1),
        (∑ i : Fin (m+1), (row i j:ℝ)*(x:ℝ)^(i:ℕ))*bernstein n j y := by
      simp_rw [hrow,mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [sum_mul]
      apply sum_congr rfl
      intro i _
      ring
    _ = _ := by
      simp_rw [hcol,sum_mul]
      rw [sum_comm]

lemma bivariate_bernstein_lower (m n : ℕ)
    (a row result : Fin (m+1) → Fin (n+1) → ℚ)
    (hr : ∀ i, row i=bernsteinTransform n (a i))
    (hc : ∀ j, (fun i => result i j)=bernsteinTransform m (fun i => row i j))
    (L : ℝ) (hL : ∀ i j, L≤ (result i j:ℝ)) (x y : I) :
    L≤ bivariatePowerValue m n a x y := by
  rw [bivariate_bernstein_identity m n a row result hr hc x y]
  exact bernstein_lower_bound_two m n (fun i j => (result i j:ℝ)) L hL x y

end CertifiedLocalPolynomial

end Height100Module99

section Height100Module100

namespace CertifiedLocalPolynomial
open TaoZetaPoly Complex Finset CertifiedLocalXi
open scoped unitInterval

end CertifiedLocalPolynomial

end Height100Module100

section Height100Module101

open Finset
set_option autoImplicit false
set_option maxHeartbeats 0
namespace TaoZetaNumerics

end TaoZetaNumerics

end Height100Module101

section Height100Module102

namespace CertifiedLocalBoxes
open CertifiedLocalCandidates CertifiedLocalPolynomial TaoZetaPoly TaoZetaNumerics
open Finset
open scoped unitInterval

end CertifiedLocalBoxes

end Height100Module102

section Height100Module103

namespace CertifiedFastLocalBoxes
open CertifiedLocalBoxes CertifiedIntegerLocalPolynomial TaoZetaNumerics Finset

end CertifiedFastLocalBoxes

end Height100Module103

section Height100Module104

namespace CertifiedStreamingBernstein
open CertifiedLocalBoxes CertifiedIntegerLocalPolynomial TaoZetaNumerics Finset

end CertifiedStreamingBernstein

end Height100Module104

section Height100Module105

namespace CertifiedStreamingLocalBoxes
open CertifiedLocalBoxes CertifiedFastLocalBoxes CertifiedStreamingBernstein
open TaoZetaNumerics

end CertifiedStreamingLocalBoxes

end Height100Module105

section Height100Module106

namespace CertifiedFastLocalBoxes
open CertifiedLocalBoxes
open CertifiedLocalPolynomial CertifiedIntegerLocalPolynomial TaoZetaNumerics Finset
open scoped unitInterval

end CertifiedFastLocalBoxes

end Height100Module106

section Height100Module107

namespace CertifiedLocalBoxes
open CertifiedLocalCandidates CertifiedLocalPolynomial CertifiedLocalXi

end CertifiedLocalBoxes

end Height100Module107

section Height100Module108

namespace CertifiedFastLocalBoxes
open CertifiedLocalBoxes CertifiedIntegerLocalPolynomial CertifiedLocalPolynomial CertifiedLocalXi
open scoped unitInterval

end CertifiedFastLocalBoxes

end Height100Module108

section Height100Module109

namespace CertifiedStreamingLocalBoxes
open CertifiedLocalBoxes CertifiedFastLocalBoxes CertifiedStreamingBernstein

end CertifiedStreamingLocalBoxes

end Height100Module109

section Height100Module110
namespace CertifiedStreamingLocalBoxes
open CertifiedLocalBoxes
end CertifiedStreamingLocalBoxes
end Height100Module110

section Height100Module111

namespace CertifiedStreamingLocalBoxes
open CertifiedFastLocalBoxes
open CertifiedLocalBoxes CertifiedLocalPolynomial CertifiedLocalXi

end CertifiedStreamingLocalBoxes

end Height100Module111

section Height100Module112

namespace CertifiedHeight100
open CertifiedPolynomialTranslation CertifiedGlobalMoments CertifiedLocalXi

end CertifiedHeight100

end Height100Module112

section Height100Module113

set_option autoImplicit false
namespace TaoFivePrimes

end TaoFivePrimes

end Height100Module113


noncomputable def _root_.TaoFivePrimes_RHLocalRoundedPolynomial
    (v : List ℤ) (_N : ℕ) (T : ℝ) (s : ℂ) : ℂ :=
  RH106Proof.CertifiedLocalXi.rotatedPolynomial
    (fun n => (v.getD n 0:ℝ)/(10^8:ℝ)) T s



namespace RH106Numerical
open Finset
noncomputable def denominator : ℕ := 8*10^64*2^4096
abbrev normalizationNat : ℕ := 10^35
noncomputable def center : ℚ := 211/2
noncomputable def chooseFast (k n : ℕ) : ℕ :=
  if n≤k then k.factorial/(n.factorial*(k-n).factorial) else 0
noncomputable def numerator (n : ℕ) : ℤ :=
  (if n=0 then (4*10^64*2^4096:ℤ) else 0)*(normalizationNat:ℤ)-
  (normalizationNat:ℤ)*∑ j ∈ range 256,
    TaoFivePrimes_RH14To100RoundedMomentData.getD j 0*(-1:ℤ)^j*
    ((2^(4096-16*j+n):ℕ):ℤ)*
    ((chooseFast (2*j+2) n:ℤ)*(211:ℤ)^(2*j+2-n)+
      (chooseFast (2*j) n:ℤ)*(211:ℤ)^(2*j-n))
noncomputable def residualCheck (n : ℕ) : Prop :=
  |(10^8:ℤ)*numerator n-rounded n*(denominator:ℤ)|≤(denominator:ℤ)
noncomputable instance (n : ℕ) : Decidable (residualCheck n) :=
  inferInstanceAs (Decidable (_≤_))
theorem residuals_checked : ∀ n : Fin 40, residualCheck n.val := by
  exact TaoFivePrimes_RH105To106TranslationCertificate.property
end RH106Numerical

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option linter.unusedSimpArgs false
namespace RH106Numerical
open Finset
lemma chooseFast_eq (k n : ℕ) : chooseFast k n=Nat.choose k n := by
  by_cases h : n≤k
  · simp only [chooseFast,if_pos h,Nat.choose_eq_factorial_div_factorial h]
  · simp only [chooseFast,if_neg h,Nat.choose_eq_zero_of_lt (lt_of_not_ge h)]
lemma monomial_scaled (k n : ℕ) :
    (Nat.choose k n:ℝ)*(211/2:ℝ)^(k-n)=
      (Nat.choose k n:ℝ)*(211:ℝ)^(k-n)*2^n/2^k := by
  by_cases h : n≤k
  · rw [div_pow,pow_sub₀ (2:ℝ) (by norm_num : (2:ℝ)≠0) h]
    field_simp
  · have hc := Nat.choose_eq_zero_of_lt (lt_of_not_ge h)
    simp [hc]
lemma dyadic_scale (j n : ℕ) (hj : j<256) :
    ((2^(4096-16*j+n):ℕ):ℝ)/(2^4096:ℝ)=2^n/(256:ℝ)^(2*j) := by
  push_cast
  have hv : (256:ℝ)^(2*j)=(2:ℝ)^(16*j) := by
    rw [show (256:ℝ)=2^8 by norm_num,←pow_mul]
    congr 1
    omega
  rw [hv,pow_add,pow_sub₀ (2:ℝ) (by norm_num : (2:ℝ)≠0) (by omega : 16*j≤4096)]
  field_simp
lemma monomial_combo (j n : ℕ) :
    ((Nat.choose (2*j+2) n:ℝ)*(211/2:ℝ)^(2*j+2-n)/2+
      (Nat.choose (2*j) n:ℝ)*(211/2:ℝ)^(2*j-n)/8)/(128:ℝ)^(2*j)=
    ((chooseFast (2*j+2) n:ℝ)*(211:ℝ)^(2*j+2-n)+
      (chooseFast (2*j) n:ℝ)*(211:ℝ)^(2*j-n))*2^n/(8*(256:ℝ)^(2*j)) := by
  simp only [chooseFast_eq]
  rw [monomial_scaled,monomial_scaled,pow_add]
  norm_num
  have hv : (256:ℝ)^(2*j)=(2:ℝ)^(2*j)*(128:ℝ)^(2*j) := by
    rw [←mul_pow]
    norm_num
  rw [hv]
  field_simp
  <;> ring

lemma term_identity (j n : ℕ) (hj : j<256) :
    ((TaoFivePrimes_RH14To100RoundedMomentData.getD j 0:ℝ)*(-1:ℝ)^j*
      ((2^(4096-16*j+n):ℕ):ℝ)*
      ((chooseFast (2*j+2) n:ℝ)*(211:ℝ)^(2*j+2-n)+
        (chooseFast (2*j) n:ℝ)*(211:ℝ)^(2*j-n)))/(denominator:ℝ)=
    RH106Proof.CertifiedPolynomialTranslation.criticalMomentCoefficient
      CertifiedGlobalMomentEnclosure.candidateMoment j*
      ((Nat.choose (2*j+2) n:ℝ)*(211/2:ℝ)^(2*j+2-n)/2+
        (Nat.choose (2*j) n:ℝ)*(211/2:ℝ)^(2*j-n)/8) := by
  have hd : (denominator:ℝ)=8*(10:ℝ)^64*(2:ℝ)^4096 := by norm_num [denominator]
  rw [hd]
  unfold RH106Proof.CertifiedPolynomialTranslation.criticalMomentCoefficient
    CertifiedGlobalMomentEnclosure.candidateMoment
  have hm := monomial_combo j n
  have hs := dyadic_scale j n hj
  calc
    _ = (TaoFivePrimes_RH14To100RoundedMomentData.getD j 0:ℝ)*(-1:ℝ)^j*
        ((chooseFast (2*j+2) n:ℝ)*(211:ℝ)^(2*j+2-n)+
          (chooseFast (2*j) n:ℝ)*(211:ℝ)^(2*j-n))/(8*(10:ℝ)^64)*
          (((2^(4096-16*j+n):ℕ):ℝ)/(2^4096:ℝ)) := by ring
    _ = (TaoFivePrimes_RH14To100RoundedMomentData.getD j 0:ℝ)/(10:ℝ)^64*(-1:ℝ)^j*
        (((chooseFast (2*j+2) n:ℝ)*(211:ℝ)^(2*j+2-n)+
          (chooseFast (2*j) n:ℝ)*(211:ℝ)^(2*j-n))*2^n/(8*(256:ℝ)^(2*j))) := by rw [hs]; ring
    _ = _ := by rw [←hm]; ring
lemma denominator_pos : 0<(denominator:ℝ) := by
  exact_mod_cast (show 0<denominator by unfold denominator; positivity)
lemma numerator_real (n : ℕ) :
    (numerator n:ℝ)/(denominator:ℝ)=
      (normalizationNat:ℝ)*RH106Proof.CertifiedPolynomialTranslation.localGlobalCoefficient
        CertifiedGlobalMomentEnclosure.candidateMoment (211/2) n := by
  have hd : (denominator:ℝ)=8*(10:ℝ)^64*(2:ℝ)^4096 := by norm_num [denominator]
  have hh : (4*(10:ℝ)^64*(2:ℝ)^4096)/(denominator:ℝ)=1/2 := by
    rw [hd]
    field_simp
    <;> ring
  let f (j : ℕ) : ℝ :=
    (TaoFivePrimes_RH14To100RoundedMomentData.getD j 0:ℝ)*(-1:ℝ)^j*
      (2:ℝ)^(4096-16*j+n)*
      ((chooseFast (2*j+2) n:ℝ)*(211:ℝ)^(2*j+2-n)+
        (chooseFast (2*j) n:ℝ)*(211:ℝ)^(2*j-n))
  have hs : (∑ j ∈ range 256, f j)/(denominator:ℝ)=
      ∑ j ∈ range 256,
        RH106Proof.CertifiedPolynomialTranslation.criticalMomentCoefficient
          CertifiedGlobalMomentEnclosure.candidateMoment j*
          ((Nat.choose (2*j+2) n:ℝ)*(211/2:ℝ)^(2*j+2-n)/2+
            (Nat.choose (2*j) n:ℝ)*(211/2:ℝ)^(2*j-n)/8) := by
    rw [sum_div]
    apply sum_congr rfl
    intro j hj
    simpa only [f,Nat.cast_pow,Nat.cast_ofNat] using term_identity j n (mem_range.mp hj)
  have he : (numerator n:ℝ)/(denominator:ℝ)=
      (normalizationNat:ℝ)*
        (((if n=0 then 4*(10:ℝ)^64*(2:ℝ)^4096 else 0)/(denominator:ℝ))-
          (∑ j ∈ range 256, f j)/(denominator:ℝ)) := by
    unfold numerator
    push_cast
    dsimp only [f]
    split_ifs <;> ring
  rw [he,hs]
  unfold RH106Proof.CertifiedPolynomialTranslation.localGlobalCoefficient
  split_ifs <;> simp only [zero_div,hh]

attribute [local irreducible] numerator rounded denominator
noncomputable def proposed (n : ℕ) : ℝ := (rounded n:ℝ)/(10^8:ℝ)
lemma rounding_error (n : ℕ) (hn : n<40) :
    |(numerator n:ℝ)/(denominator:ℝ)-proposed n|≤1/10^8 := by
  have h0 := residuals_checked (⟨n,hn⟩:Fin 40)
  change |(10^8:ℤ)*numerator n-rounded n*(denominator:ℤ)|≤(denominator:ℤ) at h0
  have h : |(10^8:ℝ)*(numerator n:ℝ)-(rounded n:ℝ)*(denominator:ℝ)|≤(denominator:ℝ) := by
    exact_mod_cast h0
  have hd := denominator_pos
  have he : (numerator n:ℝ)/(denominator:ℝ)-proposed n=
      ((10^8:ℝ)*(numerator n:ℝ)-(rounded n:ℝ)*(denominator:ℝ))/
        ((10^8:ℝ)*(denominator:ℝ)) := by
    unfold proposed
    field_simp
    <;> ring
  rw [he,abs_div,abs_of_pos (mul_pos (by positivity) hd)]
  apply (div_le_iff₀ (mul_pos (by positivity) hd)).mpr
  convert h using 1 <;> first | ring | (congr 1 <;> ring)
lemma translated_error (n : ℕ) (hn : n<40) :
    |(normalizationNat:ℝ)*RH106Proof.CertifiedPolynomialTranslation.localGlobalCoefficient
      CertifiedGlobalMomentEnclosure.candidateMoment (211/2) n-proposed n|≤1/10^8 := by
  rw [←numerator_real]
  exact rounding_error n hn
end RH106Numerical


set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option linter.unusedSimpArgs false
namespace CertifiedLocalXi
open Complex Metric
lemma center_norm_bound_1000 (T : ℝ) (hT : |T| ≤ 1000) : ‖center T‖ ≤ 1001 := by
  have h := Complex.norm_le_abs_re_add_abs_im (center T)
  norm_num [center] at h
  unfold center
  linarith
lemma center_sub_one_norm_bound_1000 (T : ℝ) (hT : |T| ≤ 1000) : ‖center T-1‖ ≤ 1001 := by
  have h := Complex.norm_le_abs_re_add_abs_im (center T-1)
  norm_num [center] at h
  unfold center
  linarith
lemma xi_circle_bound_1000 (T : ℝ) (hT : |T| ≤ 1000) (z : ℂ)
    (hz : z ∈ Metric.sphere (center T) 24) : ‖xi z‖ ≤ 400000000 := by
  have hzdist : ‖z-center T‖=24 := mem_sphere_iff_norm.mp hz
  have hre : |z.re-1/2| ≤ 24 := by
    have h := Complex.abs_re_le_norm (z-center T)
    rw [hzdist] at h
    simpa [center] using h
  have hΛ := TaoZetaWide.norm_completedRiemannZeta₀_le (s:=z)
    (by linarith [(abs_le.mp hre).1]) (by linarith [(abs_le.mp hre).2])
  have hz0 : ‖z‖ ≤ 1025 := by
    have h := norm_add_le (z-center T) (center T)
    rw [sub_add_cancel,hzdist] at h
    linarith [center_norm_bound_1000 T hT]
  have hz1 : ‖z-1‖ ≤ 1025 := by
    have h := norm_add_le (z-center T) (center T-1)
    rw [sub_add_sub_cancel,hzdist] at h
    linarith [center_sub_one_norm_bound_1000 T hT]
  unfold xi
  calc
    _ ≤ ‖(1/2:ℂ)‖+‖z*(z-1)/2*completedRiemannZeta₀ z‖ := norm_add_le _ _
    _ = 1/2+‖z‖*‖z-1‖/2*‖completedRiemannZeta₀ z‖ := by
      simp only [norm_mul,norm_div]
      norm_num
    _ ≤ 1/2+1025*1025/2*(640:ℝ) := by gcongr
    _ ≤ _ := by norm_num
lemma local_tail_norm_40 (T : ℝ) (hT : |T|≤1000) (z : ℂ)
    (hz : ‖z-center T‖≤1) :
    ‖RH106Proof.CertifiedComplexTaylor.remainder xi (center T) 40 z‖≤3/10^47 := by
  have h := RH106Proof.CertifiedComplexTaylor.remainder_bound xi xi_entire (center T)
    24 400000000 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (xi_circle_bound_1000 T hT) 40 z hz
  apply h.trans
  norm_num
end CertifiedLocalXi
namespace RH106Numerical
open Complex
lemma coefficients_rounded (n : ℕ) (hn : n<40) :
    ‖(normalizationNat:ℂ)*RH106Proof.RH1000Analytic.CertifiedTaylorQuadrature.coefficient
      RH106Proof.CertifiedLocalXi.xi (RH106Proof.CertifiedLocalXi.center (211/2)) n*
      Complex.I^n-(proposed n:ℂ)‖≤2/10^4 := by
  have hg := RH106Proof.CertifiedGlobalMoments.local_coefficient_error
    CertifiedGlobalMomentEnclosure.candidateMoment
    TaoFivePrimes.rh14to100_moments_enclosed (211/2) (by norm_num) n
  have hr := RH106Proof.CertifiedPolynomialTranslation.global_rotated_error
    CertifiedGlobalMomentEnclosure.candidateMoment (normalizationNat:ℝ)
    (211/2) (proposed n) (1/10^8) n (translated_error n hn)
  have he :
      (normalizationNat:ℂ)*RH106Proof.RH1000Analytic.CertifiedTaylorQuadrature.coefficient
        RH106Proof.CertifiedLocalXi.xi (RH106Proof.CertifiedLocalXi.center (211/2)) n*
        Complex.I^n-(proposed n:ℂ)=
      (normalizationNat:ℂ)*(RH106Proof.RH1000Analytic.CertifiedTaylorQuadrature.coefficient
        RH106Proof.CertifiedLocalXi.xi (RH106Proof.CertifiedLocalXi.center (211/2)) n-
        RH106Proof.RH1000Analytic.CertifiedTaylorQuadrature.coefficient
          (RH106Proof.CertifiedGlobalMoments.xiPolynomial
            CertifiedGlobalMomentEnclosure.candidateMoment)
          (RH106Proof.CertifiedLocalXi.center (211/2)) n)*Complex.I^n+
      ((normalizationNat:ℂ)*RH106Proof.RH1000Analytic.CertifiedTaylorQuadrature.coefficient
        (RH106Proof.CertifiedGlobalMoments.xiPolynomial
          CertifiedGlobalMomentEnclosure.candidateMoment)
        (RH106Proof.CertifiedLocalXi.center (211/2)) n*Complex.I^n-(proposed n:ℂ)) := by ring
  rw [he]
  apply (norm_add_le _ _).trans
  have hnS : 0≤(normalizationNat:ℝ) := Nat.cast_nonneg _
  have hS : (normalizationNat:ℝ)=(10:ℝ)^35 := by norm_num [normalizationNat]
  have hfirst : ‖(normalizationNat:ℂ)*(RH106Proof.RH1000Analytic.CertifiedTaylorQuadrature.coefficient
        RH106Proof.CertifiedLocalXi.xi (RH106Proof.CertifiedLocalXi.center (211/2)) n-
        RH106Proof.RH1000Analytic.CertifiedTaylorQuadrature.coefficient
          (RH106Proof.CertifiedGlobalMoments.xiPolynomial
            CertifiedGlobalMomentEnclosure.candidateMoment)
          (RH106Proof.CertifiedLocalXi.center (211/2)) n)*Complex.I^n‖≤1/10^4 := by
    simp only [norm_mul,norm_pow,norm_I,one_pow,mul_one]
    rw [show ‖(normalizationNat:ℂ)‖=(normalizationNat:ℝ) by
      norm_cast]
    calc
      _ ≤ (normalizationNat:ℝ)*(1/10^39) := mul_le_mul_of_nonneg_left hg hnS
      _ ≤ 1/10^4 := by rw [hS]; norm_num
  have hsecond : ‖(normalizationNat:ℂ)*RH106Proof.RH1000Analytic.CertifiedTaylorQuadrature.coefficient
      (RH106Proof.CertifiedGlobalMoments.xiPolynomial CertifiedGlobalMomentEnclosure.candidateMoment)
      (RH106Proof.CertifiedLocalXi.center (211/2)) n*Complex.I^n-(proposed n:ℂ)‖≤1/10^8 := by
    simpa only [Complex.ofReal_natCast] using hr
  linarith
lemma xi_approximation (z : ℂ)
    (hz : ‖z-RH106Proof.CertifiedLocalXi.center (211/2)‖≤1) :
    ‖(normalizationNat:ℂ)*RH106Proof.CertifiedLocalXi.xi z-
      RH106Proof.CertifiedLocalXi.rotatedPolynomial proposed (211/2) z‖≤1/100 := by
  have he :
      (normalizationNat:ℂ)*RH106Proof.CertifiedLocalXi.xi z-
        RH106Proof.CertifiedLocalXi.rotatedPolynomial proposed (211/2) z=
      (normalizationNat:ℂ)*RH106Proof.CertifiedComplexTaylor.remainder
        RH106Proof.CertifiedLocalXi.xi (RH106Proof.CertifiedLocalXi.center (211/2)) 40 z+
      ((normalizationNat:ℂ)*RH106Proof.CertifiedComplexTaylor.polynomial
        RH106Proof.CertifiedLocalXi.xi (RH106Proof.CertifiedLocalXi.center (211/2)) 40 z-
        RH106Proof.CertifiedLocalXi.rotatedPolynomial proposed (211/2) z) := by
    unfold RH106Proof.CertifiedComplexTaylor.remainder
    ring
  rw [he]
  apply (norm_add_le _ _).trans
  have ht := RH106Proof.CertifiedLocalXi.local_tail_norm_40 (211/2) (by norm_num) z hz
  have hp := RH106Proof.CertifiedLocalXi.rounded_polynomial_error
    (normalizationNat:ℝ) (211/2) proposed coefficients_rounded z hz
  have hfirst : ‖(normalizationNat:ℂ)*RH106Proof.CertifiedComplexTaylor.remainder
      RH106Proof.CertifiedLocalXi.xi (RH106Proof.CertifiedLocalXi.center (211/2)) 40 z‖≤3/10^12 := by
    rw [norm_mul]
    rw [show ‖(normalizationNat:ℂ)‖=(10:ℝ)^35 by norm_num [normalizationNat]]
    calc
      _ ≤ (10:ℝ)^35*(3/10^47) := mul_le_mul_of_nonneg_left ht (by positivity)
      _ ≤ 3/10^12 := by norm_num
  have hsecond : ‖(normalizationNat:ℂ)*RH106Proof.CertifiedComplexTaylor.polynomial
      RH106Proof.CertifiedLocalXi.xi (RH106Proof.CertifiedLocalXi.center (211/2)) 40 z-
      RH106Proof.CertifiedLocalXi.rotatedPolynomial proposed (211/2) z‖≤40*(2/10^4) := by
    simpa only [Complex.ofReal_natCast] using hp
  linarith
end RH106Numerical



end RH106Proof

namespace RH106Proof
namespace TaoZetaCertificate
open RH106Proof.ZetaSix

end TaoZetaCertificate
namespace CertifiedLocalXi
open RH106Proof.ZetaSix

end CertifiedLocalXi
end RH106Proof

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option linter.unusedSimpArgs false
namespace RH106Proof.CertifiedLocalXi
open Complex Metric
end RH106Proof.CertifiedLocalXi
namespace RH106Numerical
open Complex
end RH106Numerical

namespace RH106Proof
namespace RH106Numerical
noncomputable def r (i : Fin 8) (j : Fin 16) : ℚ := entry rowMatrix i j
noncomputable def b (i : Fin 8) (j : Fin 16) : ℚ := entry bernsteinMatrix i j
theorem bernstein_checked :
    (∀ i : Fin 8, ∀ j : Fin 16, r i j=RH106Proof.TaoZetaNumerics.bernsteinTransform 15 (a i) j) ∧
    (∀ i : Fin 8, ∀ j : Fin 16, b i j=RH106Proof.TaoZetaNumerics.bernsteinTransform 7 (fun u => r u j) i) ∧
    (∀ i : Fin 8, ∀ j : Fin 16, (1:ℚ) ≤ b i j) := by
  decide +kernel
end RH106Numerical

namespace RH106Numerical
lemma rotated_variable (s : ℂ) :
    RH106Proof.CertifiedLocalXi.rotatedVariable (211/2) s=
      ((s.im-211/2:ℝ):ℂ)-Complex.I*((s.re-1/2:ℝ):ℂ) := by
  apply Complex.ext <;> simp [RH106Proof.CertifiedLocalXi.rotatedVariable,
    RH106Proof.CertifiedLocalXi.center] <;> ring
lemma imaginary_identity (s : ℂ) :
    (RH106Proof.CertifiedLocalXi.rotatedPolynomial c (211/2) s).im=
      -(s.re-1/2)*RH106Proof.CertifiedLocalPolynomial.bivariatePowerValue 7 15 a
        (4*(s.re-1/2)^2) (s.im-105) := by
  have h := congrArg Complex.im (complex_identity (s.re-1/2) (s.im-211/2))
  simp only [Complex.sub_im,Complex.ofReal_im,Complex.mul_im,Complex.I_re,
    Complex.I_im,Complex.ofReal_re,zero_mul,one_mul,sub_zero,zero_add] at h
  have he : (s.im-211/2)+1/2=s.im-105 := by ring
  rw [he] at h
  unfold RH106Proof.CertifiedLocalXi.rotatedPolynomial
  simp only [rotated_variable]
  simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.neg_re,mul_zero,sub_zero] using h
attribute [local irreducible] a r b
lemma candidate_certificate (s : ℂ) (h0 : 0 ≤ s.re) (h1 : s.re ≤ 1)
    (ha : 105 ≤ s.im) (hb : s.im ≤ 106) :
    1 ≤ |(RH106Proof.CertifiedLocalXi.rotatedPolynomial proposed (211/2) s).re| ∨
      |s.re-1/2| ≤ |(RH106Proof.CertifiedLocalXi.rotatedPolynomial proposed (211/2) s).im| := by
  right
  let x : Set.Icc (0:ℝ) 1 := ⟨4*(s.re-1/2)^2,⟨by positivity,by
    nlinarith [mul_nonneg h0 (show 0 ≤ 1-s.re by linarith)]⟩⟩
  let y : Set.Icc (0:ℝ) 1 := ⟨s.im-105,⟨by linarith,by linarith⟩⟩
  have hr : ∀ i, r i=RH106Proof.TaoZetaNumerics.bernsteinTransform 15 (a i) := by
    intro i; funext j; exact bernstein_checked.1 i j
  have hc : ∀ j, (fun i => b i j)=RH106Proof.TaoZetaNumerics.bernsteinTransform 7
      (fun i => r i j) := by intro j; funext i; exact bernstein_checked.2.1 i j
  have hl : ∀ i j, (1:ℝ) ≤ (b i j:ℝ) := by intro i j; exact_mod_cast bernstein_checked.2.2 i j
  have h := RH106Proof.CertifiedLocalPolynomial.bivariate_bernstein_lower 7 15 a r b hr hc 1 hl x y
  change 1 ≤ RH106Proof.CertifiedLocalPolynomial.bivariatePowerValue 7 15 a
    (4*(s.re-1/2)^2) (s.im-105) at h
  have he : c=proposed := rfl
  rw [←he,imaginary_identity,abs_mul,abs_neg,abs_of_nonneg (by linarith :
    0 ≤ RH106Proof.CertifiedLocalPolynomial.bivariatePowerValue 7 15 a
      (4*(s.re-1/2)^2) (s.im-105))]
  exact le_mul_of_one_le_right (abs_nonneg _) h
end RH106Numerical
end RH106Proof


theorem rect_solution (s : ℂ) (h0 : 0 ≤ s.re) (h1 : s.re ≤ 1) (ha : 105 ≤ s.im) (hb : s.im ≤ 106) :
    1 ≤ |(TaoFivePrimes_RHLocalRoundedPolynomial TaoFivePrimes_RH105To106RoundedCoefficients 40 (211/2) s).re| ∨ |s.re-1/2| ≤ |(TaoFivePrimes_RHLocalRoundedPolynomial TaoFivePrimes_RH105To106RoundedCoefficients 40 (211/2) s).im| := by
  have h := RH106Proof.RH106Numerical.candidate_certificate s h0 h1 ha hb
  simpa only [RH106Proof.RH106Numerical.proposed,RH106Proof.RH106Numerical.rounded,RH106Proof.RH106Numerical.roundedNumerators,
    RH106Proof.CertifiedLocalXi.rotatedPolynomial,RH106Proof.CertifiedLocalXi.rotatedVariable,
    RH106Proof.CertifiedLocalXi.center,TaoFivePrimes_RHLocalRoundedPolynomial,
    RH106Proof.RH1000Analytic.CertifiedLocalXi.center,TaoFivePrimes_RH105To106RoundedCoefficients,Complex.ofReal_div] using h

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

section Height100Module0

open Finset
namespace CertifiedPackedConvolution

end CertifiedPackedConvolution

end Height100Module0

section Height100Module1

set_option autoImplicit false
open Finset
open scoped BigOperators

namespace CertifiedMomentConvolution

end CertifiedMomentConvolution

end Height100Module1

section Height100Module2

open Finset

namespace CertifiedTaylorQuadrature

end CertifiedTaylorQuadrature

end Height100Module2

section Height100Module3

set_option autoImplicit false
open Finset
open scoped BigOperators

namespace CertifiedMomentConvolution
open RH1000Analytic.CertifiedTaylorQuadrature

end CertifiedMomentConvolution

end Height100Module3

section Height100Module4

open Finset
namespace CertifiedExponentialJets
open RH1000Analytic.CertifiedTaylorQuadrature CertifiedMomentConvolution

end CertifiedExponentialJets

end Height100Module4

section Height100Module5

open Finset
namespace CertifiedIntegerExponentialJets
open CertifiedMomentConvolution CertifiedExponentialJets

end CertifiedIntegerExponentialJets

end Height100Module5

section Height100Module6

set_option autoImplicit false
open Finset
open scoped BigOperators
namespace CertifiedSignedODEConvolution
open CertifiedIntegerExponentialJets

end CertifiedSignedODEConvolution

end Height100Module6

section Height100Module7

set_option autoImplicit false
namespace CertifiedListODEVectors
open CertifiedSignedODEConvolution
open Finset
open scoped BigOperators

end CertifiedListODEVectors

end Height100Module7

section Height100Module8

set_option autoImplicit false
open Finset
namespace CertifiedPackedHorner
open CertifiedPackedConvolution

end CertifiedPackedHorner

namespace CertifiedPackedHorner

end CertifiedPackedHorner

end Height100Module8

section Height100Module9

namespace ZetaSix

end ZetaSix

end Height100Module9

section Height100Module10

namespace TaoZetaBounds

end TaoZetaBounds

end Height100Module10

section Height100Module11

namespace TaoZetaBounds

end TaoZetaBounds

end Height100Module11

section Height100Module12

open Finset

namespace CertifiedZetaQuadrature

end CertifiedZetaQuadrature

end Height100Module12

section Height100Module13

open Finset

namespace CertifiedZetaQuadrature

end CertifiedZetaQuadrature

end Height100Module13

section Height100Module14

namespace CertifiedZetaQuadrature

end CertifiedZetaQuadrature

end Height100Module14

section Height100Module15

open Finset
namespace CertifiedZetaQuadrature

end CertifiedZetaQuadrature

end Height100Module15

section Height100Module16

open Finset
namespace CertifiedZetaQuadrature

end CertifiedZetaQuadrature

end Height100Module16

section Height100Module17

set_option autoImplicit false
set_option exponentiation.threshold 1024
set_option maxRecDepth 10000

namespace TaoZetaWide256

end TaoZetaWide256

end Height100Module17

section Height100Module18

open Finset
open scoped BigOperators
set_option autoImplicit false
set_option exponentiation.threshold 1024

namespace TaoZetaGlobal

end TaoZetaGlobal

end Height100Module18

section Height100Module19

set_option autoImplicit false

namespace TaoZetaCertificate

end TaoZetaCertificate

end Height100Module19

section Height100Module20

set_option autoImplicit false

namespace TaoZetaCertificate

end TaoZetaCertificate

end Height100Module20

section Height100Module21

set_option autoImplicit false

namespace TaoZetaCertificate

end TaoZetaCertificate

end Height100Module21

section Height100Module22

open Finset
namespace CertifiedComplexTaylor
open RH1000Analytic.CertifiedTaylorQuadrature

end CertifiedComplexTaylor

end Height100Module22

section Height100Module23

set_option autoImplicit false

namespace TaoZetaWide

end TaoZetaWide

end Height100Module23

section Height100Module24

namespace CertifiedLocalXi

end CertifiedLocalXi

end Height100Module24

section Height100Module25

open Finset
namespace CertifiedGlobalMoments
open CertifiedZetaQuadrature

end CertifiedGlobalMoments

end Height100Module25

section Height100Module26

open Finset
namespace CertifiedEvenPolynomial

end CertifiedEvenPolynomial

end Height100Module26

section Height100Module27

namespace CertifiedLocalXi

end CertifiedLocalXi

end Height100Module27

section Height100Module28

namespace CertifiedLocalXi

end CertifiedLocalXi

end Height100Module28

section Height100Module29

open Finset
namespace CertifiedLocalXi

end CertifiedLocalXi

end Height100Module29

section Height100Module30

open Finset
namespace CertifiedLocalXi

end CertifiedLocalXi

end Height100Module30

section Height100Module31

open Finset
namespace CertifiedPolynomialTranslation
open RH1000Analytic.CertifiedTaylorQuadrature

end CertifiedPolynomialTranslation

end Height100Module31

section Height100Module32

open Finset
namespace CertifiedPolynomialTranslation
open RH1000Analytic.CertifiedTaylorQuadrature CertifiedGlobalMoments

end CertifiedPolynomialTranslation

end Height100Module32

section Height100Module33

set_option maxRecDepth 10000
set_option exponentiation.threshold 1024

namespace CertifiedDenseGlobalPolynomial
open Finset CertifiedPolynomialTranslation

end CertifiedDenseGlobalPolynomial

end Height100Module33

section Height100Module34

set_option autoImplicit false
open Finset
open scoped BigOperators

namespace CertifiedFixedPoint

end CertifiedFixedPoint

end Height100Module34

section Height100Module35

set_option autoImplicit false
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024
namespace CertifiedFixedPoint

end CertifiedFixedPoint

end Height100Module35

section Height100Module36

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

namespace CertifiedThetaPoints
open CertifiedFixedPoint

end CertifiedThetaPoints

end Height100Module36

section Height100Module37

set_option autoImplicit false
set_option maxHeartbeats 0
open Finset
open scoped BigOperators

namespace CertifiedHighPrecisionPi

end CertifiedHighPrecisionPi

end Height100Module37

section Height100Module38

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1024
set_option Elab.async false

namespace CertifiedHighPrecisionPi

end CertifiedHighPrecisionPi

end Height100Module38

section Height100Module39

set_option autoImplicit false
set_option maxHeartbeats 0
namespace CertifiedFixedPoint

end CertifiedFixedPoint

end Height100Module39

section Height100Module40

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 1024

namespace CertifiedThetaPoints
open CertifiedFixedPoint CertifiedHighPrecisionPi

end CertifiedThetaPoints

end Height100Module40

section Height100Module41

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

namespace CertifiedThetaPoints
open CertifiedFixedPoint

end CertifiedThetaPoints

end Height100Module41

section Height100Module42

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace CertifiedThetaCandidates
open CertifiedThetaPoints CertifiedFixedPoint

end CertifiedThetaCandidates

end Height100Module42

section Height100Module43

namespace CertifiedStreamingODE
open CertifiedSignedODEConvolution

end CertifiedStreamingODE

end Height100Module43

section Height100Module44

set_option autoImplicit false
set_option maxHeartbeats 0
namespace CertifiedJetRecords
open CertifiedThetaCandidates CertifiedThetaPoints CertifiedFixedPoint
open CertifiedListODEVectors CertifiedPackedConvolution CertifiedStreamingODE

end CertifiedJetRecords

end Height100Module44

section Height100Module45

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 20000

namespace CertifiedJetRecords
open CertifiedThetaPoints

end CertifiedJetRecords

end Height100Module45

section Height100Module46

end Height100Module46

section Height100Module47

namespace CertifiedJetRecords

end CertifiedJetRecords

end Height100Module47

section Height100Module48

set_option autoImplicit false
namespace CertifiedJetRecords
open CertifiedFixedPoint CertifiedThetaPoints CertifiedSignedODEConvolution
open CertifiedListODEVectors CertifiedStreamingODE CertifiedIntegerExponentialJets

end CertifiedJetRecords

end Height100Module48

section Height100Module49

set_option autoImplicit false
namespace CertifiedFixedPoint

end CertifiedFixedPoint

end Height100Module49

section Height100Module50

namespace CertifiedZetaQuadrature

end CertifiedZetaQuadrature

end Height100Module50

section Height100Module51

open Finset
namespace CertifiedZetaQuadrature
set_option exponentiation.threshold 512
open RH1000Analytic.CertifiedTaylorQuadrature CertifiedMomentConvolution

end CertifiedZetaQuadrature

end Height100Module51

section Height100Module52

open Finset
namespace CertifiedZetaQuadrature
open RH1000Analytic.CertifiedTaylorQuadrature CertifiedMomentConvolution CertifiedExponentialJets

end CertifiedZetaQuadrature

end Height100Module52

section Height100Module53

open Finset
namespace CertifiedJetRecords
open CertifiedFixedPoint CertifiedThetaPoints CertifiedIntegerExponentialJets
open CertifiedZetaQuadrature CertifiedMomentConvolution CertifiedTaylorQuadrature

end CertifiedJetRecords

end Height100Module53

section Height100Module54

open Finset
namespace CertifiedMomentConvolution
open RH1000Analytic.CertifiedTaylorQuadrature

end CertifiedMomentConvolution

end Height100Module54

section Height100Module55

open Finset
namespace CertifiedMomentConvolution
open RH1000Analytic.CertifiedTaylorQuadrature

set_option exponentiation.threshold 512

end CertifiedMomentConvolution

end Height100Module55

section Height100Module56

open Finset
namespace CertifiedZetaQuadrature

end CertifiedZetaQuadrature

end Height100Module56

section Height100Module57

open Finset
namespace CertifiedZetaQuadrature

end CertifiedZetaQuadrature

end Height100Module57

section Height100Module58
namespace CertifiedZetaQuadrature
end CertifiedZetaQuadrature

end Height100Module58

section Height100Module59

open Finset
namespace CertifiedGlobalQuadrature
open CertifiedZetaQuadrature CertifiedTaylorQuadrature

end CertifiedGlobalQuadrature

end Height100Module59

section Height100Module60

open Finset
namespace CertifiedZetaQuadrature
open CertifiedMomentConvolution CertifiedTaylorQuadrature

end CertifiedZetaQuadrature

end Height100Module60

section Height100Module61

open Finset
namespace CertifiedZetaQuadrature
open RH1000Analytic.CertifiedTaylorQuadrature CertifiedMomentConvolution
set_option exponentiation.threshold 1024

end CertifiedZetaQuadrature

end Height100Module61

section Height100Module62

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
open Finset
open scoped BigOperators

namespace CertifiedGlobalJetCenters
open CertifiedJetRecords CertifiedThetaPoints CertifiedFixedPoint
open CertifiedMomentConvolution CertifiedZetaQuadrature

end CertifiedGlobalJetCenters

end Height100Module62

section Height100Module63

set_option autoImplicit false
open Finset
open scoped BigOperators
namespace CertifiedPackedCorrelation
open CertifiedSignedODEConvolution CertifiedListODEVectors CertifiedPackedConvolution

end CertifiedPackedCorrelation

end Height100Module63

section Height100Module64

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace CertifiedMomentWeights
open CertifiedMomentConvolution

end CertifiedMomentWeights

end Height100Module64

section Height100Module65

namespace CertifiedExponentialIntegerSequence

end CertifiedExponentialIntegerSequence

end Height100Module65

section Height100Module66

set_option autoImplicit false
set_option maxHeartbeats 0
open Finset
open scoped BigOperators
namespace CertifiedMomentArithmetic
open CertifiedFixedPoint CertifiedExponentialIntegerSequence
open CertifiedMomentConvolution

end CertifiedMomentArithmetic

end Height100Module66

section Height100Module67

set_option autoImplicit false
namespace CertifiedPackedExtraction
open CertifiedSignedODEConvolution

end CertifiedPackedExtraction

end Height100Module67

section Height100Module68

set_option autoImplicit false
set_option maxHeartbeats 0
namespace CertifiedMomentRecords
open CertifiedGlobalJetCenters CertifiedThetaCandidates CertifiedThetaPoints
open CertifiedJetRecords CertifiedFixedPoint CertifiedPackedConvolution
open CertifiedMomentArithmetic CertifiedListODEVectors CertifiedPackedExtraction

end CertifiedMomentRecords

end Height100Module68

section Height100Module69

namespace CertifiedExponentialSequenceCheck
open CertifiedExponentialIntegerSequence

end CertifiedExponentialSequenceCheck

end Height100Module69

section Height100Module70

namespace CertifiedPackedExponentialSequence
open CertifiedPackedConvolution CertifiedExponentialSequenceCheck

end CertifiedPackedExponentialSequence

end Height100Module70

section Height100Module71

namespace CertifiedChunkedExponentialSequence
open CertifiedPackedConvolution CertifiedPackedExponentialSequence

end CertifiedChunkedExponentialSequence

end Height100Module71

section Height100Module72

namespace CertifiedChunkedEncoding
open CertifiedPackedConvolution CertifiedPackedExponentialSequence
open CertifiedChunkedExponentialSequence

end CertifiedChunkedEncoding

end Height100Module72

section Height100Module73

set_option autoImplicit false
set_option maxHeartbeats 0
namespace CertifiedMomentSequenceCache
open CertifiedMomentRecords CertifiedMomentArithmetic CertifiedPackedConvolution
open CertifiedExponentialIntegerSequence CertifiedExponentialSequenceCheck
open CertifiedChunkedEncoding CertifiedListODEVectors CertifiedPackedExtraction

end CertifiedMomentSequenceCache

end Height100Module73

section Height100Module74

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
set_option exponentiation.threshold 20000

namespace CertifiedMomentRecords

open CertifiedListODEVectors CertifiedPackedExtraction CertifiedMomentArithmetic

end CertifiedMomentRecords

end Height100Module74

section Height100Module75
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace CertifiedMomentRecords

end CertifiedMomentRecords

end Height100Module75

section Height100Module76

end Height100Module76

section Height100Module77
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace CertifiedLocalCandidates

end CertifiedLocalCandidates

end Height100Module77

section Height100Module78

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
set_option exponentiation.threshold 20000

namespace CertifiedGlobalTranslation
open CertifiedMomentRecords CertifiedPackedHorner CertifiedSignedODEConvolution
open CertifiedPackedExtraction CertifiedListODEVectors

end CertifiedGlobalTranslation

end Height100Module78

section Height100Module79

open Finset
namespace CertifiedPolynomialTranslation

end CertifiedPolynomialTranslation

end Height100Module79

section Height100Module80

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
set_option exponentiation.threshold 20000
namespace CertifiedTranslationConvolution
open CertifiedGlobalTranslation CertifiedPackedConvolution CertifiedListODEVectors
open CertifiedExponentialIntegerSequence CertifiedPackedExtraction

end CertifiedTranslationConvolution

end Height100Module80

section Height100Module81

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace CertifiedPackedTranslation
open CertifiedTranslationConvolution CertifiedGlobalTranslation
open CertifiedPackedConvolution CertifiedPackedExtraction CertifiedExponentialIntegerSequence

end CertifiedPackedTranslation

end Height100Module81

section Height100Module82

set_option autoImplicit false
set_option maxHeartbeats 0
namespace CertifiedLiteralTranslation
open CertifiedTranslationConvolution CertifiedGlobalTranslation
open CertifiedPackedConvolution CertifiedPackedExtraction CertifiedExponentialIntegerSequence

end CertifiedLiteralTranslation

end Height100Module82

section Height100Module83
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace CertifiedLiteralTranslation

end CertifiedLiteralTranslation

end Height100Module83

section Height100Module84

namespace CertifiedExponentialSequenceBound
open CertifiedExponentialSequenceCheck CertifiedPackedExponentialSequence
open CertifiedPackedConvolution
set_option maxRecDepth 100000
set_option exponentiation.threshold 8192

end CertifiedExponentialSequenceBound

end Height100Module84

section Height100Module85

set_option autoImplicit false
open Finset
namespace CertifiedPackedHorner
open RH1000Analytic.CertifiedTaylorQuadrature CertifiedPolynomialTranslation

end CertifiedPackedHorner

namespace CertifiedPackedHorner
open RH1000Analytic.CertifiedTaylorQuadrature
end CertifiedPackedHorner

namespace CertifiedPackedHorner
open RH1000Analytic.CertifiedTaylorQuadrature
end CertifiedPackedHorner

namespace CertifiedPackedHorner
open RH1000Analytic.CertifiedTaylorQuadrature CertifiedPolynomialTranslation

end CertifiedPackedHorner

end Height100Module85

section Height100Module86

set_option autoImplicit false
open Finset
namespace CertifiedTranslationAlgebra
open CertifiedPolynomialTranslation CertifiedPackedHorner CertifiedListODEVectors
open CertifiedPackedCorrelation CertifiedPackedConvolution CertifiedSignedODEConvolution

end CertifiedTranslationAlgebra

namespace CertifiedTranslationAlgebra
open CertifiedPackedConvolution CertifiedSignedODEConvolution

end CertifiedTranslationAlgebra

end Height100Module86

section Height100Module87

set_option autoImplicit false
set_option maxHeartbeats 0
open Finset
namespace CertifiedMomentRecords
open CertifiedPackedCorrelation CertifiedMomentArithmetic CertifiedMomentConvolution
open CertifiedListODEVectors CertifiedPackedExtraction CertifiedSignedODEConvolution
open CertifiedGlobalJetCenters CertifiedFixedPoint CertifiedPackedConvolution

end CertifiedMomentRecords

end Height100Module87

section Height100Module88

set_option autoImplicit false
namespace CertifiedIntegerRounding

end CertifiedIntegerRounding

end Height100Module88

section Height100Module89

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Finset
open scoped BigOperators

namespace CertifiedGlobalMomentEnclosure
open CertifiedMomentRecords CertifiedMomentArithmetic CertifiedGlobalJetCenters
open CertifiedZetaQuadrature CertifiedIntegerRounding

end CertifiedGlobalMomentEnclosure

end Height100Module89

section Height100Module90

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
open Finset
namespace CertifiedGlobalTranslation
open CertifiedPackedHorner CertifiedListODEVectors CertifiedPackedExtraction
open CertifiedSignedODEConvolution CertifiedTaylorQuadrature CertifiedPolynomialTranslation

end CertifiedGlobalTranslation

end Height100Module90

section Height100Module91

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
open Finset
namespace CertifiedPackedTranslation
open CertifiedTranslationConvolution CertifiedGlobalTranslation
open CertifiedPackedConvolution CertifiedListODEVectors CertifiedPackedExtraction
open CertifiedSignedODEConvolution CertifiedTranslationAlgebra CertifiedPackedExponentialSequence

end CertifiedPackedTranslation

end Height100Module91

section Height100Module92

namespace CertifiedPackedTranslation
open CertifiedTranslationConvolution CertifiedGlobalTranslation CertifiedPolynomialTranslation

end CertifiedPackedTranslation

end Height100Module92

section Height100Module93

set_option autoImplicit false
set_option exponentiation.threshold 8192
namespace CertifiedLiteralTranslation
open CertifiedTranslationConvolution CertifiedGlobalTranslation
open CertifiedPackedConvolution CertifiedPackedExtraction

end CertifiedLiteralTranslation

end Height100Module93

section Height100Module94

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TaoZetaPoly

end TaoZetaPoly

end Height100Module94

section Height100Module95

namespace CertifiedLocalPolynomial
open Finset CertifiedLocalXi

end CertifiedLocalPolynomial

end Height100Module95

section Height100Module96

namespace CertifiedIntegerLocalPolynomial
open Finset

end CertifiedIntegerLocalPolynomial

end Height100Module96

section Height100Module97

open Finset
set_option autoImplicit false

namespace TaoZetaNumerics

end TaoZetaNumerics

end Height100Module97

section Height100Module98

open Finset
set_option autoImplicit false
set_option maxHeartbeats 0

namespace TaoZetaNumerics

end TaoZetaNumerics

end Height100Module98

section Height100Module99

namespace CertifiedLocalPolynomial
open Finset TaoZetaNumerics

end CertifiedLocalPolynomial

end Height100Module99

section Height100Module100

namespace CertifiedLocalPolynomial
open Finset CertifiedLocalXi

end CertifiedLocalPolynomial

end Height100Module100

section Height100Module101

open Finset
set_option autoImplicit false
set_option maxHeartbeats 0
namespace TaoZetaNumerics

end TaoZetaNumerics

end Height100Module101

section Height100Module102

namespace CertifiedLocalBoxes
open CertifiedLocalCandidates CertifiedLocalPolynomial TaoZetaNumerics
open Finset

end CertifiedLocalBoxes

end Height100Module102

section Height100Module103

namespace CertifiedFastLocalBoxes
open CertifiedLocalBoxes CertifiedIntegerLocalPolynomial TaoZetaNumerics Finset

end CertifiedFastLocalBoxes

end Height100Module103

section Height100Module104

namespace CertifiedStreamingBernstein
open CertifiedLocalBoxes CertifiedIntegerLocalPolynomial TaoZetaNumerics Finset

end CertifiedStreamingBernstein

end Height100Module104

section Height100Module105

namespace CertifiedStreamingLocalBoxes
open CertifiedLocalBoxes CertifiedFastLocalBoxes CertifiedStreamingBernstein
open TaoZetaNumerics

end CertifiedStreamingLocalBoxes

end Height100Module105

section Height100Module106

namespace CertifiedFastLocalBoxes
open CertifiedLocalBoxes
open CertifiedLocalPolynomial CertifiedIntegerLocalPolynomial TaoZetaNumerics Finset

end CertifiedFastLocalBoxes

end Height100Module106

section Height100Module107

namespace CertifiedLocalBoxes
open CertifiedLocalCandidates CertifiedLocalPolynomial CertifiedLocalXi

end CertifiedLocalBoxes

end Height100Module107

section Height100Module108

namespace CertifiedFastLocalBoxes
open CertifiedLocalBoxes CertifiedIntegerLocalPolynomial CertifiedLocalPolynomial CertifiedLocalXi

end CertifiedFastLocalBoxes

end Height100Module108

section Height100Module109

namespace CertifiedStreamingLocalBoxes
open CertifiedLocalBoxes CertifiedFastLocalBoxes CertifiedStreamingBernstein

end CertifiedStreamingLocalBoxes

end Height100Module109

section Height100Module110

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

namespace CertifiedStreamingLocalBoxes
open CertifiedLocalBoxes

end CertifiedStreamingLocalBoxes

end Height100Module110

section Height100Module111

namespace CertifiedStreamingLocalBoxes
open CertifiedFastLocalBoxes
open CertifiedLocalBoxes CertifiedLocalPolynomial CertifiedLocalXi

end CertifiedStreamingLocalBoxes

end Height100Module111

section Height100Module112

namespace CertifiedHeight100
open CertifiedPolynomialTranslation CertifiedGlobalMoments CertifiedLocalXi

end CertifiedHeight100

end Height100Module112

section Height100Module113

set_option autoImplicit false
namespace TaoFivePrimes

end TaoFivePrimes

end Height100Module113

namespace RH106Proof.CertifiedLocalXi
lemma rotatedPolynomial_entire (b : ℕ → ℝ) (T : ℝ) :
    Differentiable ℂ (rotatedPolynomial b T) := by
  unfold rotatedPolynomial rotatedVariable
  fun_prop
end RH106Proof.CertifiedLocalXi

set_option autoImplicit false
set_option maxHeartbeats 0
namespace RH106Closure
noncomputable def proposed (n : ℕ) : ℝ :=
  (TaoFivePrimes_RH105To106RoundedCoefficients.getD n 0:ℝ)/(10^8:ℝ)
lemma polynomial_eq (s : ℂ) :
    RH106Proof.CertifiedLocalXi.rotatedPolynomial proposed (211/2) s=
      TaoFivePrimes_RHLocalRoundedPolynomial TaoFivePrimes_RH105To106RoundedCoefficients
        40 (211/2) s := by
  show RH106Proof.CertifiedLocalXi.rotatedPolynomial
      (fun n => (TaoFivePrimes_RH105To106RoundedCoefficients.getD n 0:ℝ)/(10^8:ℝ))
      (211/2) s =
    RH106Proof.CertifiedLocalXi.rotatedPolynomial
      (fun n => (TaoFivePrimes_RH105To106RoundedCoefficients.getD n 0:ℝ)/(10^8:ℝ))
      (211/2) s
  rfl
lemma certificate (s : ℂ) (h0 : 0 ≤ s.re) (h1 : s.re ≤ 1)
    (ha : 105 ≤ s.im) (hb : s.im ≤ 106) :
    1 ≤ |(RH106Proof.CertifiedLocalXi.rotatedPolynomial proposed (211/2) s).re| ∨
      |s.re-1/2| ≤ |(RH106Proof.CertifiedLocalXi.rotatedPolynomial proposed (211/2) s).im| := by
  have h := rect_solution s h0 h1 ha hb
  rw [←polynomial_eq] at h
  exact h
lemma xi_nonzero_off_line (s : ℂ) (h0 : 0 ≤ s.re) (h1 : s.re ≤ 1)
    (ha : 105 ≤ s.im) (hb : s.im ≤ 106) (hneq : s.re ≠ 1/2) :
    RH106Proof.CertifiedLocalXi.xi s ≠ 0 := by
  have hi : |s.im-211/2| ≤ 1/2 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hf : Differentiable ℂ (fun z => (RH106Proof.RH106Numerical.normalizationNat:ℂ)*RH106Proof.CertifiedLocalXi.xi z) :=
    RH106Proof.CertifiedLocalXi.xi_entire.const_mul _
  have hp := RH106Proof.CertifiedLocalXi.rotatedPolynomial_entire proposed (211/2)
  have hc : ∀ y : ℝ, (((RH106Proof.RH106Numerical.normalizationNat:ℂ)*RH106Proof.CertifiedLocalXi.xi
      (RH106Proof.CertifiedLocalXi.center y))-
      RH106Proof.CertifiedLocalXi.rotatedPolynomial proposed (211/2)
        (RH106Proof.CertifiedLocalXi.center y)).im=0 := by
    intro y
    have hxi := RH106Proof.CertifiedLocalXi.xi_critical_real y
    have hP := RH106Proof.CertifiedLocalXi.rotatedPolynomial_critical_real proposed (211/2) y
    have hN : ((RH106Proof.RH106Numerical.normalizationNat:ℂ)).im = 0 := by
      simp [RH106Proof.RH106Numerical.normalizationNat]
    rw [Complex.sub_im, Complex.mul_im, hxi, hP, hN]
    ring
  have h := RH106Proof.CertifiedLocalXi.nonzero_of_local_certificate
    (fun z => (RH106Proof.RH106Numerical.normalizationNat:ℂ)*RH106Proof.CertifiedLocalXi.xi z)
    (RH106Proof.CertifiedLocalXi.rotatedPolynomial proposed (211/2)) hf hp
    (211/2) (by intro z hz; exact RH106Proof.RH106Numerical.xi_approximation z hz)
    hc s h0 h1 hi hneq (certificate s h0 h1 ha hb)
  have hcst : (RH106Proof.RH106Numerical.normalizationNat:ℂ) ≠ 0 := by
    norm_num [RH106Proof.RH106Numerical.normalizationNat]
  intro hz
  exact h (by simp [hz, hcst])
end RH106Closure

theorem solution (s : ℂ) (hs : riemannZeta s=0) (h0 : 0 < s.re) (h1 : s.re < 1)
    (ha : 105 ≤ s.im) (hb : s.im ≤ 106) : s.re=1/2 := by
  by_contra hneq
  have hxi : RH106Proof.CertifiedLocalXi.xi s ≠ 0 :=
    RH106Closure.xi_nonzero_off_line s h0.le h1.le ha hb hneq
  have hz : riemannZeta s ≠ 0 :=
    RH106Proof.CertifiedLocalXi.xi_nonzero_implies_zeta h0 h1 hxi
  exact hz hs
