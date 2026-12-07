-- Prove2me | Theorems.hex_f9.hex_b4.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_BlockRange_stableY_87fc7dc1d08d
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_BlockRange_stableY_87fc7dc1d08d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T17:02:25.551134+00:00
-- url     : https://prove2.me/theorems/f9b49cc6-82c8-52c6-97c0-a5f8e8129f79
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part Block Range stable Y 87fc7dc1d08d: P2 M Global Theory Companion Theory Hypotheses  Levi Part Block Range stable Y 87fc7dc1d08d
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part Block Range stable Y 87fc7dc1d08d construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part Block Range stable Y 87fc7dc1d08d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/UnitaryAdelicUnipotentLift.lean#L249-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/UnitaryAdelicUnipotentLift.lean#L249-L256

import Mathlib
import Definitions.hex_9d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfSlices
import Definitions.hex_a2.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockEmb
import Definitions.hex_f0.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LeviEqISupParts
import Definitions.hex_26.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockEmbNormalises
import Definitions.hex_e6.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_UnitaryAdelicUnipotentLift
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.BlockRange
open GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.Comm
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {r : ℕ}
variable {X Y : Matrix (Fin n) (Fin r) E} {l d : ℕ}
variable (hCM : IsCMExt F E σ) (hJ : IsHermND σ J) (hW : IsWittFrame σ J X Y)
include hCM hJ hW

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_BlockRange_stableY_87fc7dc1d08d {h : l + d ≤ r} {u : GAd σ J} (hu : IsBlockPoint σ J X Y h u) {I : Set (Fin r)}
    (hI : (∀ a, bIdx h a ∈ I) ∨ ∀ a, bIdx h a ∉ I) {y} (hy : y ∈ colSpan F Y I) :
    (GlobalTheory.AdelicU.matHom (AF F) σ J u).1 *ᵥ y ∈ colSpan F Y I := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«BlockRange».«stableY» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_BlockRange_stableY_87fc7dc1d08d
