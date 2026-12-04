-- Prove2me | Theorems.hex_ef.hex_73.Thm_GlobalTheory_ResDeg_blocks_prod
-- name    : GlobalTheory.ResDeg.blocks_prod
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T07:18:36.234594+00:00
-- url     : https://prove2.me/theorems/ef73c47f-f02d-5b14-b5bd-865474366dd0
-- title:
--   Res Deg: blocks prod
-- statement:
--   The Res Deg construction uses the blocks prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FamilyPolynomialDegreeLeRank.lean#L46-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FamilyPolynomialDegreeLeRank.lean#L46-L57

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_a4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FamilyPolynomialDegreeLeRank
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Cx Polynomial
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ResDeg
variable {K : Type} [Field K]

theorem GlobalTheory.ResDeg.blocks_prod {q : ℕ} (t : ℕ) (hq : (q : K) ≠ 0) (l : List K) (hl : ∀ ν ∈ l, ν ≠ 0) :
    (l.map fun ν => Formalism.L2.Col.blockPoly ν q t).prod ≠ 0 ∧
      (l.map fun ν => Formalism.L2.Col.blockPoly ν q t).prod.natDegree = l.length * t := by sorry
