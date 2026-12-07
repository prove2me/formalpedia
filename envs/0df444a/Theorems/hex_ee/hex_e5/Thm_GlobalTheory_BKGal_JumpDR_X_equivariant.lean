-- Prove2me | Theorems.hex_ee.hex_e5.Thm_GlobalTheory_BKGal_JumpDR_X_equivariant
-- name    : GlobalTheory.BKGal.JumpDR.X_equivariant
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:20:01.447485+00:00
-- url     : https://prove2.me/theorems/eee56b25-9857-5686-8b9f-4a14540f181e
-- title:
--   Jump DR: X equivariant
-- statement:
--   The Jump DR construction uses the X equivariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BcrisTensorLatticeToDeRhamEquivariant.lean#L22-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BcrisTensorLatticeToDeRhamEquivariant.lean#L22-L43

import Mathlib
import Definitions.hex_33.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZAEqAlgebraMapPt
import Definitions.hex_26.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BcrisTensorLatticeToDeRhamEquivariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory GlobalTheory.BKGal GlobalTheory.BKGal.JumpDR

theorem GlobalTheory.BKGal.JumpDR.X_equivariant (l : ℕ) [Fact l.Prime] (Pl : LocPrime l) (AI : LocAinf l Pl) (Td : LocTied l Pl AI)
    (LL : FinExt l) (T : QLat LL) (X : TW (OB l ↥(OL LL)) T →+ T.V ⊗[ℚ_[l]] Pl.R.BdR)
    (hX : ∀ (o : ↥(OL LL)) (b : Per.Bcris l) (x : ↥T.L.T),
      X ((o ⊗ₜ[ℤ_[l]] b) ⊗ₜ[↥(OL LL)] x) = ((o : ↥LL.1) • (x : T.V)) ⊗ₜ[ℚ_[l]] GlobalTheory.BKGal.JumpDR.cB Td b)
    (g : Gl l) (b : TW (OB l ↥(OL LL)) T) :
    X (actB (sQ l) T g b) = actVdR (Pl.PD (Formalism.MainNotions.ElementDenominator.qlExt l)) T.ρ g (X b) := by sorry
