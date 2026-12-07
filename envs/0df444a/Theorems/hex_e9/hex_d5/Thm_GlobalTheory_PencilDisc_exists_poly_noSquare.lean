-- Prove2me | Theorems.hex_e9.hex_d5.Thm_GlobalTheory_PencilDisc_exists_poly_noSquare
-- name    : GlobalTheory.PencilDisc.exists_poly_noSquare
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T19:00:43.86604+00:00
-- url     : https://prove2.me/theorems/e9d54c0f-0ce6-5c1a-8c55-f3dca6035860
-- title:
--   Pencil Disc: exists poly no Square
-- statement:
--   The Pencil Disc construction uses the exists poly no Square property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ResultantDerivativeNeZero.lean#L67-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ResultantDerivativeNeZero.lean#L67-L99

import Mathlib
import Definitions.hex_63.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JoinCastSucc
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_61.hex_29.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_FramedLatticeZeroCycleHeight
import Definitions.hex_18.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapLine
import Definitions.hex_d0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PencilLinePolynomialNatDegreeLeAndCoeffStatement
import Definitions.hex_f2.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalDegreePencilLineDiscriminantLeStatement
import Definitions.hex_c7.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NotSquareLinearFactorOfPencilLineDiscriminantNeZStatement
import Definitions.hex_ac.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreduciblePencilLinePolynomialGenericLineStatement
import Definitions.hex_dd.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResultantDerivativeNeZero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights GlobalTheory GlobalTheory.ChowHt GlobalTheory.Adelic GlobalTheory.HSCore GlobalTheory.HSChoice
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.PencilDisc

theorem GlobalTheory.PencilDisc.exists_poly_noSquare : ∀ (F : Type) [Field F] [CharZero F] (D N δ : ℕ) (f : MvPolynomial (Fin (D + 1) × Fin N) F), 1 ≤ δ → IsMultiHomogeneous (fun _ => δ) f → Irreducible (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) f) → ∃ Q : MvPolynomial (Fin D × Fin N) F, Q ≠ 0 ∧ Q.totalDegree ≤ 2 * D * δ ^ 2 ∧ ∀ (K : Type) [Field K] [Algebra F K] (s : Fin D → Fin N → K), aeval (fun p : Fin D × Fin N => s p.1 p.2) Q ≠ 0 → NoSquare (spec s f) := by sorry
