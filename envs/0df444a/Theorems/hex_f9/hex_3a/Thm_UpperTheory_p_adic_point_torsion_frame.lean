-- Prove2me | Theorems.hex_f9.hex_3a.Thm_UpperTheory_p_adic_point_torsion_frame
-- name    : UpperTheory.p_adic_point_torsion_frame
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:39:00.420678+00:00
-- url     : https://prove2.me/theorems/f93a724a-8754-5815-80be-56a0caa53055
-- title:
--   Upper Theory: p adic point torsion frame
-- statement:
--   The Upper Theory construction uses the p adic point torsion frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/PAdicPointTorsionFrame.lean#L115-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/PAdicPointTorsionFrame.lean#L115-L147

import Definitions.hex_5f.hex_29.Def_Development_AutomorphicArithmetic_LocalEmbeddings_RootFrame
import Definitions.hex_48.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeTateKernel
import Definitions.hex_61.hex_24.Def_Development_AutomorphicArithmetic_DivisorFrames_AlgebraicPAdicPointLifts
import Definitions.hex_67.hex_48.Def_Development_AutomorphicArithmetic_DivisorFrames_LevelReductionTorsionCharacter
import Definitions.hex_7a.hex_78.Def_Development_AutomorphicArithmetic_DivisorFrames_WeilPairingLabelsTorsionPoints
import Definitions.hex_24.hex_64.Def_Development_AutomorphicArithmetic_DivisorFrames_TateModulePairingCongruence
import Definitions.hex_7b.hex_70.Def_Development_AutomorphicArithmetic_DivisorFrames_TangentBasisLieCoordinates
import Definitions.hex_83.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateLatticeSpansStatement
import Definitions.hex_7b.hex_33.Def_Development_AutomorphicArithmetic_DivisorFrames_PAdicPointTorsionFrame
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_24.hex_a2.Thm_GlobalTheory_AdicCompl_isAdicComplete
import Theorems.hex_8b.hex_10.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_IsIntegers_isAdicComplete
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.LineNorm
open Formalism.MainNotions.DIV.Cons (intO)
open scoped TensorProduct Matrix
open MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Pdiv GlobalTheory.HTLat GlobalTheory.CompHt GlobalTheory.FlatCore GlobalTheory.FlatModel GlobalTheory.RootFrame
open scoped NNReal
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete

theorem UpperTheory.p_adic_point_torsion_frame :
    GlobalTheory.IndefiniteRowSideFullHecke.HodgeTateKernel.HodgeTateKernelAtPoint → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c (algebraMap (𝓞 c.F) c.F)) [IsLocallyNoetherian Z.X], Z.X.IsSeparated → ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (yb : Sp 𝓞_ℂ_[p] ⟶ Z.X) (yy : Sp ℂ_[p] ⟶ Xo.XF c), 1 ≤ n → spMap (algebraMap 𝓞_ℂ_[p] ℂ_[p]) ≫ yb = yy ≫ Z.j → AlgDef (spMap (algebraMap 𝓞_ℂ_[p] ℂ_[p]) ≫ yb) → ∀ ch : Dw.La → TorsChar Z.t yb (p ^ n), WeilLab Z (algebraMap 𝓞_ℂ_[p] ℂ_[p]) yb yy (p ^ n) ch → ∀ (g : ℕ) (e : Fin g → (Sp (DualNumber 𝓞_ℂ_[p]) ⟶ Z.t.G.left)), IsTanBasis Z.t yb e → ∃ b, HTLin Dw Z.t p n (algebraMap 𝓞_ℂ_[p] ℂ_[p]) yb ch e b := by sorry
