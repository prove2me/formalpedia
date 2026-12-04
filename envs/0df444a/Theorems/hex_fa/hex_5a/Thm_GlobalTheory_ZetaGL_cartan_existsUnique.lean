-- Prove2me | Theorems.hex_fa.hex_5a.Thm_GlobalTheory_ZetaGL_cartan_existsUnique
-- name    : GlobalTheory.ZetaGL.cartan_existsUnique
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:00:49.311156+00:00
-- url     : https://prove2.me/theorems/fa5a3e1c-84fd-5573-a0c5-54fa7cc40de6
-- title:
--   Zeta GL: cartan exists Unique
-- statement:
--   The Zeta GL construction uses the cartan exists Unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnramifiedZetaSumGLCosets.lean#L21-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnramifiedZetaSumGLCosets.lean#L21-L39

import Mathlib
import Definitions.hex_3a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConstMemBddAut
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_4e.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GradedSeriesContinuationDominatedStatement
import Definitions.hex_bc.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasSumHeckeEigenvalueGeneratingSeriesGLStatement
import Definitions.hex_26.hex_48.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSatakeParamTrivialBoundUnitaryGLStatement
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_8d.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SatakeVectorHeckeEigenvalueStatement
import Definitions.hex_12.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasSumCardCosetsDiagonalDoubleCosetGLStatement
import Definitions.hex_8e.hex_87.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnramifiedZetaSumGLCosets
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.LFun GlobalTheory.AdelicU GlobalTheory.PRep GlobalTheory.FinZeta GlobalTheory.AdelicScalar GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.LiftRows
open Formalism.IndefR.Lev (levG levChi IsBaseFrame)
open Formalism.UG (IsUnifV qV IsUnramInv GU KU IsInertAt Hecke dosetInd IsCommensurated)
open Formalism.MainNotions.SchurIrreducible (IsSplit)
open GlobalTheory.LGrp (IsUnitarisable IsIrrSmooth bcParam)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ZetaGL

theorem GlobalTheory.ZetaGL.cartan_existsUnique (E : Type) [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)) (r : ℕ)
    {ϖ : w.adicCompletion E} (hϖ : IsUnifV E w ϖ) (T : (Fin r → ℤ) → GL (Fin r) (w.adicCompletion E))
    (hT : ∀ d, (T d).1 = Matrix.diagonal fun i => ϖ ^ d i) (g : GL (Fin r) (w.adicCompletion E)) :
    ∃! d : {d : Fin r → ℤ // Antitone d},
      g ∈ DoubleCoset.doubleCoset (T d.1) (KGL w r : Set (GL (Fin r) (w.adicCompletion E))) (KGL w r) := by sorry
