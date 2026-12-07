-- Prove2me | Theorems.hex_e3.hex_6a.Thm_GlobalTheory_MaxCptConj_exists_invariant_posDef
-- name    : GlobalTheory.MaxCptConj.exists_invariant_posDef
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:22:12.510951+00:00
-- url     : https://prove2.me/theorems/e36a0791-cbde-5acb-87c9-fe2636ae60e7
-- title:
--   Max Cpt Conj: exists invariant pos Def
-- statement:
--   The Max Cpt Conj construction uses the exists invariant pos Def property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaxCompactConjugate.lean#L20-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaxCompactConjugate.lean#L20-L65

import Mathlib
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_c5.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxCompactConjugate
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
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut
open scoped TensorProduct
open GlobalTheory GlobalTheory.MaxCptConj
open scoped ComplexOrder MatrixOrder
variable {n : ℕ}

theorem GlobalTheory.MaxCptConj.exists_invariant_posDef {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (f : G →* Matrix (Fin n) (Fin n) ℂ) (hf : Continuous f) :
    ∃ P : Matrix (Fin n) (Fin n) ℂ, P.PosDef ∧ ∀ g, (f g)ᴴ * P * f g = P := by sorry
