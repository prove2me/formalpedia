-- Prove2me | Theorems.hex_de.hex_84.Thm_OptORAM_optorama_reb_merge
-- name    : OptORAM.optorama_reb_merge
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-12T18:25:15.128571+00:00
-- url     : https://prove2.me/theorems/de84bb27-f64c-5efe-b91a-22800a8ae3e8
-- title:
--   OptORAMa: merge coupling for the rebuild access (instance)
-- statement:
--   At an access `c < T` followed by a rebuild, under the extract-loop guard `hgk`: for every post-access state `ω` of the world and controller state `x` satisfying the invariant `GoodR`, every extract decision vector `xe` equal to the instance's `pJ.xl (c+1)`, early-extract tapes `ue` matching the controller's extract draw `vX`, and every tape `vA` of the access circuit `cA`, there is a coupling `K` of (a) the world's merge tape (uniform on `MT hC (layX …)`) and (b) the controller's merge circuit tape (uniform on `Circuit.Tape (pJ.cB (c+1))`), with exactly these two marginals, such that on every outcome in its support, running the controller's merge phases (`p1020 …`, phases 10–20) yields a state satisfying the merge invariant `MrgM` with the world state after the merge. This is the body of `MrgHyp` at the instance arguments (so it discharges `hMrg` of `optorama_reb_generic`).
-- source:
--   Asharov, Komargodski, Lin, Nayak, Peserico, Shi, OptORAMa: Optimal Oblivious RAM, eprint 2018/892, https://eprint.iacr.org/2018/892; intermediate object of the Lean proof of OptORAM.optorama_hard (Theorem 9.2)

import Mathlib
import Definitions.hex_76.hex_60.Def_OblivRAM
import Definitions.hex_e5.hex_1f.Def_OptORAMMachine
import Definitions.hex_da.hex_49.Def_OptORAMWorld
import Definitions.hex_50.hex_85.Def_OptORAMBridge
import Definitions.hex_7c.hex_f2.Def_OptORAMReb

-- Rationale: merge coupling at the instance, used by optorama_step_reb; split out of the rebuild proof (~1.3 MB).

set_option autoImplicit false

namespace OptORAM

open OblivRAM OblivRAMLib OblivHT OblivHT2 Headline.Dict Headline.DView Headline.Contr Headline.Access
  Headline.WOL
open Headline.WInst Headline.RInst Headline.HInst Headline.HBud Headline.WRelI Headline.WRelR10
  Headline.HSched Headline.Rebuild Headline.WRelQ OblivCircuit Headline.WMerge Headline.WRelGM Headline.WRelR3
  Headline.WRelR6 Headline.WRel Headline.WSim Headline.WOram Headline.Dict Headline.Access Headline.CCall
  Headline.WRelR5 Headline.PRun Headline.WIdeal Headline.WSeg
open Headline

variable {w : ℕ}
variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
  (Q : WOL.Pub w) (O : Oracle w) {NL : ℕ} (A : OblivRAM.Adversary w NL) (T : ℕ) (L : List Trace)
  (Tl : ℕ → ℕ) (Sim : ℕ → ℕ → PMF (List Trace))
  (κ : (i : ℕ) → OblivHT2.StashKernel w (nW N lam i) (mS lam) (mS lam))
  (hw : 990 < 2 ^ w) (fP : ℕ)
  (hlay : ∀ j < (withR (aJ hX hC h) (pJ hX hC h)).L, ∀ x,
    (((withR (aJ hX hC h) (pJ hX hC h)).csb j ≤ x ∧ x < (withR (aJ hX hC h) (pJ hX hC h)).csb j + 990) ∨
      ((withR (aJ hX hC h) (pJ hX hC h)).cbase j ≤ x ∧
        x < (withR (aJ hX hC h) (pJ hX hC h)).cbase j + (withR (aJ hX hC h) (pJ hX hC h)).cSp j)) →
    (x < (withR (aJ hX hC h) (pJ hX hC h)).baseP ∨
        (withR (aJ hX hC h) (pJ hX hC h)).baseP + (withR (aJ hX hC h) (pJ hX hC h)).SpP ≤ x) ∧
      (x < (withR (aJ hX hC h) (pJ hX hC h)).sbP ∨ (withR (aJ hX hC h) (pJ hX hC h)).sbP + 960 ≤ x))
  (hLw : (withR (aJ hX hC h) (pJ hX hC h)).L < 2 ^ w)
  (hcCE : ∀ j < (withR (aJ hX hC h) (pJ hX hC h)).L, (pJ hX hC h).cCE j < 2 ^ w * 2 ^ w)

/-- **The merge coupling at the instance (piece of `OptORAM.optorama_hard`).** For the
concrete instance (`aJ`, `pJ`, `PbI Q`, `bpI T L`, the hybrid tables `MW`/`fW`, merge tapes `MT ∘ layX` with the
uniform law, merge map `mGW`), at an access `c < T` followed by a rebuild and under the extract-loop
guard `hgk`: from every post-access state satisfying `GoodR` whose extract draw carries the world's
early-extract tapes, the world's merge tape and the controller's merge-circuit tape `cB` can be coupled
(uniform marginals) so that the merge invariant `MrgM` holds after phases 10–20 on every coupled
outcome. This is the body of `MrgHyp` at these arguments. -/
theorem optorama_reb_merge (hT : T ≤ 2 ^ w) {c : ℕ} (hcT : c < T) (hd : due (2 ^ l0 lam) (c + 1) = true)
    (hgk : gokT (withR (aJ hX hC h) (pJ hX hC h)).SpP ((pJ hX hC h).CX (c + 1))
      (sumLen (bpI hX hC h T L).L ((bpI hX hC h T L).ipF c + Dict.cnt ((withR (aJ hX hC h) (pJ hX hC h)).pL c) +
        Dict.cnt ((withR (aJ hX hC h) (pJ hX hC h)).pI c)))
      ((List.range (pJ hX hC h).nX).map fun l => (bpI hX hC h T L).L.getD ((bpI hX hC h T L).ipF c +
        Dict.cnt ((withR (aJ hX hC h) (pJ hX hC h)).pL c) + Dict.cnt ((withR (aJ hX hC h) (pJ hX hC h)).pI c) + l) []) =
      true) :
    ∀ (xe : ℕ → Bool) (ue : (i : ℕ) → Fin (WInst.fW hX h i) → Tape.Coin (WInst.MW hX h i))
      (ω : (WPW (PbI hX hC h Q) A (nW N lam) (WInst.MW hX h) (WInst.fW hX h) Tl Sim κ
        (fun X => MT hC (layX hX hC h X)) (fun X => PMF.uniformOfFintype (MT hC (layX hX hC h X)))
        (mGW hX hC h (WOL.wol (PbI hX hC h Q) A (n1W hX hC h)))).St)
      (x : CSt w (withR (aJ hX hC h) (pJ hX hC h)).NP)
      (vA : OblivCircuit.Circuit.Tape ((pJ hX hC h).cA (c + 1)))
      (vX : (dXc (withR (aJ hX hC h) (pJ hX hC h)) (pJ hX hC h) O hw fP hlay (fCv hX h) hLw hcCE (c + 1)
        (withR (aJ hX hC h) (pJ hX hC h)).L).V),
      GoodR (withR (aJ hX hC h) (pJ hX hC h)) (PbI hX hC h Q) (bpI hX hC h T L) O A (nW N lam)
        (WInst.MW hX h) (WInst.fW hX h) Tl Sim κ (fun X => MT hC (layX hX hC h X))
        (fun X => PMF.uniformOfFintype (MT hC (layX hX hC h X)))
        (mGW hX hC h (WOL.wol (PbI hX hC h Q) A (n1W hX hC h))) c xe ue ω x →
      (∀ j, xe j = (pJ hX hC h).xl (c + 1) j) →
      (∀ j (hj : j < (withR (aJ hX hC h) (pJ hX hC h)).L) (hx : (pJ hX hC h).xl (c + 1) j = true),
        xtN (withR (aJ hX hC h) (pJ hX hC h)) (pJ hX hC h) O hw fP hlay (fCv hX h) hLw hcCE (c + 1)
            (withR (aJ hX hC h) (pJ hX hC h)).L vX j hj hx =
          WRelF.tc (hMeI hX hC h T L hT hcT hd j hj hx) (hfueI hX hC h T L hd j hj hx)
            (ue (bt (bpI hX hC h T L).KL (c / (bpI hX hC h T L).P0) j))) →
      ∃ K : PMF (MT hC (layX hX hC h ((c + 1) / (bpI hX hC h T L).P0)) ×
          OblivCircuit.Circuit.Tape ((pJ hX hC h).cB (c + 1))),
        K.map Prod.fst = PMF.uniformOfFintype (MT hC (layX hX hC h ((c + 1) / (bpI hX hC h T L).P0))) ∧
        K.map Prod.snd = PMF.uniformOfFintype (OblivCircuit.Circuit.Tape ((pJ hX hC h).cB (c + 1))) ∧
        ∀ q ∈ K.support, ∀ (rh' : Regs w 1021) (mh' : Mem w) (t' : Trace) (ds' : DS w) (bh' : Hist w),
          (cstep (withR (aJ hX hC h) (pJ hX hC h)).NP (withR (aJ hX hC h) (pJ hX hC h)).hNP
            (fun k => (bpI hX hC h T L).L.getD k [])
            ((p1020 (withR (aJ hX hC h) (pJ hX hC h)) (pJ hX hC h) O hw fP hlay (fCv hX h) hLw hcCE (c + 1)
              vA vX q.2).map liftH) x).1.2 = (some (rh', mh', t'), ds', bh') →
          MrgM (withR (aJ hX hC h) (pJ hX hC h)) (pJ hX hC h) (PbI hX hC h Q) (bpI hX hC h T L) A (nW N lam)
            (WInst.MW hX h) (WInst.fW hX h) Tl Sim κ (fun X => MT hC (layX hX hC h X))
            (fun X => PMF.uniformOfFintype (MT hC (layX hX hC h X)))
            (mGW hX hC h (WOL.wol (PbI hX hC h Q) A (n1W hX hC h))) c q.1
            { ω with r := WOL.stC (PbI hX hC h Q) c ω.r } mh' := by
  sorry

end OptORAM
