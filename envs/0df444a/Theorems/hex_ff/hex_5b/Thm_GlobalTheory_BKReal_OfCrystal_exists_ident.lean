-- Prove2me | Theorems.hex_ff.hex_5b.Thm_GlobalTheory_BKReal_OfCrystal_exists_ident
-- name    : GlobalTheory.BKReal.OfCrystal.exists_ident
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:15:02.85769+00:00
-- url     : https://prove2.me/theorems/ff5b1c84-4ea7-5b6e-bbe0-97dda0c1eace
-- title:
--   Of Crystal: exists ident
-- statement:
--   The Of Crystal construction uses the exists ident property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsBreuilKisinModuleBasisOfFCrystal.lean#L244-L312
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsBreuilKisinModuleBasisOfFCrystal.lean#L244-L312

import Mathlib
import Definitions.hex_cc.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsIterateDerivative
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_68.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrismaticFCrystalValueLocalPrismAinfWittTensor
import Definitions.hex_80.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FreeOfXRegularQuotientTorsionFreeScalarTower
import Definitions.hex_aa.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBreuilKisinModuleBasisOfFCrystal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.Per PowerSeries
open GlobalTheory GlobalTheory.BKReal GlobalTheory.BKReal.OfCrystal
variable {l : ℕ} [hl : Fact l.Prime] {a : ℕ} [NeZero a] {e : ℕ} [NeZero e]
  {O : Type} (K : Type) [CommRing O] [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O]
  [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K]
  (t : Wq l a →ₐ[ℤ_[l]] O) (ϖ : PiSys l e)
variable {K}

theorem GlobalTheory.BKReal.OfCrystal.exists_ident {V : Type} [AddCommGroup V] [Module (OW l O) V] (F : V →+ V)
    (hF : ∀ (r : OW l O) (x : V), F (r • x) = frobOW l O r • F x) {n q : ℕ}
    (b : Module.Basis (Fin n) (OW l O) V) (N : AddSubgroup V)
    (hb : ∀ j, b j ∈ N) (hN : ∀ x ∈ N, ∀ j, ∃ f, b.repr x j = iR K t ϖ f)
    (hs : ∀ f, ∀ x ∈ N, iR K t ϖ f • x ∈ N)
    (h1 : ∀ x ∈ N, ∃ k : ℕ, iR K t ϖ (fun _ => EIn l e _) ^ k • F x ∈ N)
    (c : Fin q → V) (hc : ∀ i, c i ∈ N)
    (h2 : ∀ x ∈ N, ∃ (k : ℕ) (s : Fin q → ZMod a → A O K),
      iR K t ϖ (fun _ => EIn l e _) ^ k • x = ∑ i, iR K t ϖ (s i) • F (c i)) :
    ∃ P : PhiMod O K l e a (Fin n),
      (∀ v, b.equivFun.symm (phiW t ϖ P v) = F (b.equivFun.symm v)) ∧ ∀ y, y ∈ N ↔
      ∃ (m : Vec K a (Fin n)) (hm : m ∈ P.M), y = b.equivFun.symm (toW t ϖ P ⟨m, mem_ME_of_mem_M hm⟩) := by sorry
