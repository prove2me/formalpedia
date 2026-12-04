-- Prove2me | Theorems.hex_db.hex_b1.Thm_PositivityTheory_SiegelWeilFormula_Krd_DM_exists_rat
-- name    : PositivityTheory.SiegelWeilFormula.Krd.DM.exists_rat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T15:03:20.911934+00:00
-- url     : https://prove2.me/theorems/dbb10ec4-7023-52ff-980c-1a6e3e8b6f99
-- title:
--   DM: exists rat
-- statement:
--   The DM construction uses the exists rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/CayleyTransform/UnitaryGroupInverseFormula.lean#L56-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/CayleyTransform/UnitaryGroupInverseFormula.lean#L56-L69

import Definitions.hex_21.hex_05.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_OrthogonalFormMulTranspose
import Definitions.hex_d0.hex_90.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_UnitaryGroupInverseFormula
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Krd PositivityTheory.SiegelWeilFormula.Krd.DM
open PositivityTheory.SiegelWeilFormula.Krd.DC
variable {n : ℕ}

theorem PositivityTheory.SiegelWeilFormula.Krd.DM.exists_rat {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
    (hcm : IsCMExt F E σ) (τ : E →+* ℂ) {ε : ℤˣ} {ζ : ℂ} (hζ : ε = -1 ∧ ζ = 1 ∨ ε = 1 ∧ ζ = Complex.I) {O : Set (GR n)}
    (hO : IsOpen O) {y : GR n} (hy : y ∈ O) :
    ∃ (X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E) (hX : InU (Qc n ε)ᵀ (X.map τ)), Phi hζ ⟨X.map τ, hX⟩ ∈ O := by sorry
