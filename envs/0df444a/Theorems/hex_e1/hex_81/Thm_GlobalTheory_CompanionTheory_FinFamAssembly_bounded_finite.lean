-- Prove2me | Theorems.hex_e1.hex_81.Thm_GlobalTheory_CompanionTheory_FinFamAssembly_bounded_finite
-- name    : GlobalTheory.CompanionTheory.FinFamAssembly.bounded_finite
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:23:11.951996+00:00
-- url     : https://prove2.me/theorems/e1812ce8-98fa-5b9d-a4d4-43983a9b3370
-- title:
--   Fin Fam Assembly: bounded finite
-- statement:
--   The Fin Fam Assembly construction uses the bounded finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ShapeMemBounded.lean#L62-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ShapeMemBounded.lean#L62-L68

import Mathlib
import Definitions.hex_57.hex_15.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_FiniteDiscreteFamilies_FinCut
import Definitions.hex_93.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShapeMemBounded
import Theorems.hex_59.hex_c7.Thm_GlobalTheory_FockCompare_Chart_bounded
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC
open PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.One PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB.F.F5
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FinFamAssembly
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.CompanionTheory.FinFamAssembly.bounded_finite (n : ℕ) (m : (E →+* ℂ) → Multiset ℂ) : (bounded E n m).Finite := by sorry
