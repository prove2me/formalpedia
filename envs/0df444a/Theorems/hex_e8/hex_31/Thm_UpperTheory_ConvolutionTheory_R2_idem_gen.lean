-- Prove2me | Theorems.hex_e8.hex_31.Thm_UpperTheory_ConvolutionTheory_R2_idem_gen
-- name    : UpperTheory.ConvolutionTheory.R2.idem_gen
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-17T23:49:30.067959+00:00
-- url     : https://prove2.me/theorems/e831d1aa-c0d5-5691-95a8-08e50f77af6d
-- title:
--   R2: idem gen
-- statement:
--   The R2 construction uses the idem gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/UnitaryActions/HomCommTrivial.lean#L41-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/UnitaryActions/HomCommTrivial.lean#L41-L54

import Definitions.hex_97.hex_2e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnitaryActions_CellGeneric
import Definitions.hex_34.hex_5c.Def_GroundTheory_HeightsAndTheta_Theta_Weil_Birational
import Definitions.hex_76.hex_64.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnitaryActions_HomCommTrivial
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open scoped Classical
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.R2
variable {F : Type} [Field F] [NumberField F]

theorem UpperTheory.ConvolutionTheory.R2.idem_gen (e : A F) (he : e * e = e) (H : Subgroup (G1 F)) (hn : ∀ b, nU (e * b) ∈ H) (hl : ∀ c, nL (e * c) ∈ H)
    (g : G1 F) (hg : ∀ i j, (1 - e) * g i j = (1 - e) * (1 : Matrix (Fin 2) (Fin 2) (A F)) i j) : g ∈ H := by sorry
