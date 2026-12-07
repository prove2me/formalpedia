-- Prove2me | Theorems.hex_f5.hex_09.Thm_GlobalTheory_Hk3_HoweG_gramClass_orbit_mod_lower
-- name    : GlobalTheory.Hk3.HoweG.gramClass_orbit_mod_lower
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T20:16:09.171661+00:00
-- url     : https://prove2.me/theorems/f509c1db-6f05-54f8-aef7-89c1764bb50f
-- title:
--   Howe G: gram Class orbit mod lower
-- statement:
--   The Howe G construction uses the gram Class orbit mod lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsConjugateModelExtremalDualParameter.lean#L16-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsConjugateModelExtremalDualParameter.lean#L16-L129

import Mathlib
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_42.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemIntMat
import Definitions.hex_83.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeModelVacuumTranslateClassesIndependent
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SelfDualOne
import Definitions.hex_3a.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalLatticeVacuumMemSpanFixedStatement
import Definitions.hex_3c.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SelfDualLatticeEqUnitaryMulIntegralGLStatement
import Definitions.hex_e9.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GramClassTranslateSumMemSpanSelfDualLatticeVacuaStatement
import Definitions.hex_c1.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MatrixLatticeIndexLeOfIntegralKernelStatement
import Definitions.hex_88.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIntUnitaryOfGramClassStatement
import Definitions.hex_e0.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsConjugateModelExtremalDualParameter
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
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
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.HoweG

theorem GlobalTheory.Hk3.HoweG.gramClass_orbit_mod_lower : ∀ (L : Type) [Field L] [CharZero L] [Valued L (WithZero (Multiplicative ℤ))] [CompleteSpace L] (ϖ : L) (σ : L →+* L) (q : ℕ) (δ : L)
    (n n' : ℕ) (JS : GL (Fin n) L) (JT : GL (Fin n') L) (ψ : AddChar L ℂ) (M : Type) [AddCommGroup M] [Module ℂ M]
    (ρ : Matrix (Fin n') (Fin n) L → Module.End ℂ M)
    (ω : Formalism.UG.UJ σ (JS : Matrix (Fin n) (Fin n) L) × Formalism.UG.UJ σ (JT : Matrix (Fin n') (Fin n') L) →* Module.End ℂ M), GlobalTheory.Hk3.LocPair ϖ σ q δ JS JT ψ ρ ω → ∀ s : M, s ≠ 0 → GlobalTheory.Hk3.LocVac ρ s →
    Submodule.span ℂ (Set.range fun x => ρ x s) = ⊤ → ∀ x : Matrix (Fin n') (Fin n) L,
    (∀ i j, (x * ((JS⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) * Matrix.transpose (x.map σ)) i j ∈ Formalism.UG.intL L) →
    ∃ v ∈ Submodule.span ℂ (Set.range fun g : Formalism.UG.UJ σ (JS : Matrix (Fin n) (Fin n) L) => ω (g, 1) s),
      ∃ u ∈ Submodule.span ℂ {v : M | ∃ y : Matrix (Fin n') (Fin n) L, GlobalTheory.Hk3.HoweDuality.latIdx y < GlobalTheory.Hk3.HoweDuality.latIdx x ∧ v = ρ y s},
        v - u ∈ Submodule.span ℂ {v : M | ∃ h : Formalism.UG.UJ σ (JT : Matrix (Fin n') (Fin n') L), (h : GL (Fin n') L) ∈ Formalism.UG.GLint (Fin n') (Formalism.UG.intL L) ∧
          v = ρ (((h : GL (Fin n') L) : Matrix (Fin n') (Fin n') L) * x) s} ∧ v - u ≠ 0 := by sorry
