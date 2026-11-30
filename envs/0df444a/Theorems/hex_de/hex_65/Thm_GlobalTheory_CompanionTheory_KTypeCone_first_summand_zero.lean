-- Prove2me | Theorems.hex_de.hex_65.Thm_GlobalTheory_CompanionTheory_KTypeCone_first_summand_zero
-- name    : GlobalTheory.CompanionTheory.KTypeCone.first_summand_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:28:46.865791+00:00
-- url     : https://prove2.me/theorems/de65d368-e539-5a08-b294-526488782f19
-- title:
--   KType Cone: first summand zero
-- statement:
--   The KType Cone construction uses the first summand zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealKTypesInCone.lean#L362-L415
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealKTypesInCone.lean#L362-L415

import Mathlib
import Definitions.hex_03.hex_ee.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_MuQMemHarmSet
import Definitions.hex_a5.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealKTypesInCone
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KTypeCone
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open Formalism.REAL (GlRel KHighest)
variable {n : ℕ} {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
local notation "𝐘" => WithLp 2 (V × W)

theorem GlobalTheory.CompanionTheory.KTypeCone.first_summand_zero {E1 E2 : Fin n → Fin n → Module.End ℂ V} {F1 F2 : Fin n → Fin n → Module.End ℂ W}
    (hp : IsPair E1 E2)
    (hunit : ∀ a b (x y : 𝐘), ⟪kF (sumF E1 F1) (sumF E2 F2) a b x, y⟫_ℂ = ⟪x, kF (sumF E1 F1) (sumF E2 F2) b a y⟫_ℂ)
    (hloc : ∀ y : 𝐘, ∃ S : Submodule ℂ 𝐘, FiniteDimensional ℂ S ∧ y ∈ S ∧
      ∀ a b, ∀ w ∈ S, kF (sumF E1 F1) (sumF E2 F2) a b w ∈ S)
    {μ : Fin n → ℝ} {v : V} {f : W} (hv : v ∈ hwSp E1 E2 μ) (hf : f ≠ 0)
    (hmult : ∀ w ∈ hwSp (sumF E1 F1) (sumF E2 F2) μ, w ∈ genN (pairAlg E1 E2 F1 F2) (WithLp.toLp 2 (v, f)) →
      ∃ c : ℂ, w = c • (WithLp.toLp 2 (v, f) : 𝐘))
    {u : V} (hu : (WithLp.toLp 2 (u, 0) : 𝐘) ∈ genN (pairAlg E1 E2 F1 F2) (WithLp.toLp 2 (v, f))) : u = 0 := by sorry
