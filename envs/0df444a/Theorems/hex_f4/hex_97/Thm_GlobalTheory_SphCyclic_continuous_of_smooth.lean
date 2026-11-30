-- Prove2me | Theorems.hex_f4.hex_97.Thm_GlobalTheory_SphCyclic_continuous_of_smooth
-- name    : GlobalTheory.SphCyclic.continuous_of_smooth
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:05:27.113439+00:00
-- url     : https://prove2.me/theorems/f49789b7-d9ad-50b7-9cba-190a278c20b1
-- title:
--   Sph Cyclic: continuous of smooth
-- statement:
--   The Sph Cyclic construction uses the continuous of smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IrreducibleOfFixedLine.lean#L131-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IrreducibleOfFixedLine.lean#L131-L137

import Mathlib
import Definitions.hex_69.hex_47.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralIntegralGLMulRightComplexProductSigma
import Definitions.hex_bd.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviIntegralFacts
import Definitions.hex_7c.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFixedIff
import Definitions.hex_f5.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IrreducibleOfFixedLine
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology
open scoped ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.SphCyclic
variable {G : Type} [Group G]
variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem GlobalTheory.SphCyclic.continuous_of_smooth {f : G → ℂ} (hf : ∀ᶠ g in 𝓝 (1 : G), ∀ x, f (x * g) = f x) : Continuous f := by sorry
