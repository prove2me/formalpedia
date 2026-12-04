-- Prove2me | Theorems.hex_f1.hex_9f.Thm_GlobalTheory_Pst_EnlargeCoeff_chg_letterMap
-- name    : GlobalTheory.Pst.EnlargeCoeff.chg_letterMap
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:44:19.059985+00:00
-- url     : https://prove2.me/theorems/f19f06ab-4851-5eac-8b85-baae5b84c142
-- title:
--   Enlarge Coeff: chg letter Map
-- statement:
--   The Enlarge Coeff construction uses the chg letter Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CharpolyWeilDelignePotSemistableEnlargeCoefficie.lean#L51-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CharpolyWeilDelignePotSemistableEnlargeCoefficie.lean#L51-L57

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_b3.hex_04.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CommuteIsNilpotentOfUnipotent
import Definitions.hex_9a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankLetterHomComp
import Definitions.hex_20.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharpolyWeilDelignePotSemistableEnlargeCoefficie
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial GlobalTheory.Pst
open GlobalTheory.WeilDeligne TensorProduct Module Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory GlobalTheory.Pst GlobalTheory.Pst.EnlargeCoeff
variable {K₁ K₂ U D₁ D₂ : Type} [Field K₁] [Field K₂] [Field U]
  [AddCommGroup D₁] [Module K₁ D₁] [AddCommGroup D₂] [Module K₂ D₂]
  (m₁ : U →+* End K₁ D₁) (m₂ : U →+* End K₂ D₂) (F : Type) [Field F] [Algebra K₁ F] [Algebra K₂ F]
  (τ : U →+* F) (s : K₁ →+* K₂) (hs : ∀ a, algebraMap K₂ F (s a) = algebraMap K₁ F a)
  (T : D₁ →+ D₂) (hT : ∀ (a : K₁) x, T (a • x) = s a • T x)
variable (hm : ∀ c x, T (m₁ c x) = m₂ c (T x))

theorem GlobalTheory.Pst.EnlargeCoeff.chg_letterMap (S₁ : End K₁ D₁) (hS₁ : ∀ c, S₁ * m₁ c = m₁ c * S₁) (S₂ : End K₂ D₂)
    (hS₂ : ∀ c, S₂ * m₂ c = m₂ c * S₂) (hTS : ∀ x, T (S₁ x) = S₂ (T x)) (y : Letter m₁ F τ) :
    chg m₁ m₂ F τ s hs T hT hm (letterMap m₁ F τ S₁ hS₁ y) = letterMap m₂ F τ S₂ hS₂ (chg m₁ m₂ F τ s hs T hT hm y) := by sorry
