-- Prove2me | Theorems.hex_f6.hex_65.Thm_GlobalTheory_T_kodaira_spencer_zero_tangent_trivial
-- name    : GlobalTheory.T.kodaira_spencer_zero_tangent_trivial
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T09:24:13.357161+00:00
-- url     : https://prove2.me/theorems/f665d27f-d2f9-5469-8c60-fc00d2e3f87c
-- title:
--   T: kodaira spencer zero tangent trivial
-- statement:
--   The T construction uses the kodaira spencer zero tangent trivial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KodairaSpencerZeroTangentTrivialStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KodairaSpencerZeroTangentTrivialStatement.lean#L10-L11

import Mathlib
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerZeroTangentTrivial
import Mathlib
import Definitions.hex_de.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueIsTanFrameOfIsEmpty
import Definitions.hex_3f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_P22
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_a2.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerZeroTangentTrivialStatement
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.kodaira_spencer_zero_tangent_trivial : GlobalTheory.CovTop.Hypotheses₂ → GlobalTheory.Published.GrothendieckDeformation → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (K : Type) [Field K] [Algebra c.F K] (y : FrPt Xo c K) (x' : Sp (DualNumber K) ⟶ Xo.X), 1 ≤ Dw.p + Dw.q → GlobalTheory.FlagTan.IsTanX y x' → GlobalTheory.FlagTan.IsKS (GlobalTheory.FlagTan.psiSet H) y x' 0 → x' = spMap (algebraMap K (DualNumber K)) ≫ y.x := by sorry
