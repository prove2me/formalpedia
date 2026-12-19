-- Prove2me | Theorems.hex_fa.hex_ee.Thm_P06_OverlapCutsetRepair
-- name    : P06_OverlapCutsetRepair
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T22:34:10.808115+00:00
-- url     : https://prove2.me/theorems/faee93db-36d5-5d99-a9a8-5c92265a1764
-- title:
--   A common raw-support cutset permits shared Boolean repair of a source DAG
-- statement:
--   Let P(Y) be the output of a supplied s-gate F₂ arithmetic DAG in m clause slots, of syntactic degree d. Each slot is replaced by a product of at most w factors x_i or 1+x_i. A single t-element set T of raw indices contains every index repeated within a clause and every intersection of the two child supports of a multiplication gate, with supports propagated by union. If P(0)=0 and P(F) equals one on the Boolean cube, there is a repair R(x,Z) homogeneous linear in Boolean slots and independent of Y. Both R and P+R vanish at zero slots. Substituting Y=F and Z_i=x_i²+x_i into P+R yields one in the ordinary polynomial ring. The repair has degree at most t+wd−1 with truncated subtraction; the corrected degree is at most max(d,t+wd−1). The corrected polynomial needs at most s+(2^t−1)(10s+16mw+8) shared binary arithmetic gates with free variable and constant inputs.
-- source:
--   P06:v3:20261218T061545Z:01, Share ordinary Boolean corrections for circuits with a small global support-overlap cutset. Formalized by recursively splitting one cut variable at a time.

import Definitions.hex_b8.hex_3b.Def_P06_OverlapCutsetRepairModel
open CutsetIPS MvPolynomial

theorem P06_OverlapCutsetRepair {n m : Nat} (F : CNF n m) (T : Finset (Fin n)) (g : Node n m) (s w : Nat)
    (hc : ∃ U, DAG F T s U ∧ g ∈ U) (hw : ∀ j, (F j).length ≤ w) (hl : LeafCover F T)
    (hz : bind₁ (0 : Fin m → P n) g.val = 0)
    (cube : ∀ b : Fin n → K, aeval b (bind₁ (native F) g.val) = 1) :
    CutsetIPS.Statement F T g s w := by sorry
