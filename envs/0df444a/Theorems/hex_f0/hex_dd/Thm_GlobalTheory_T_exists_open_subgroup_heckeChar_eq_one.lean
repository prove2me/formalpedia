-- Prove2me | Theorems.hex_f0.hex_dd.Thm_GlobalTheory_T_exists_open_subgroup_heckeChar_eq_one
-- name    : GlobalTheory.T.exists_open_subgroup_heckeChar_eq_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:30:56.254527+00:00
-- url     : https://prove2.me/theorems/f0dd529b-7296-5df4-995d-10f21d016a6e
-- title:
--   T: exists open subgroup hecke Char eq one
-- statement:
--   The T construction uses the exists open subgroup hecke Char eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsOpenUnitSubgroupKerStatement.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsOpenUnitSubgroupKerStatement.lean#L10-L13

import Mathlib
import Definitions.hex_c2.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsOpenUnitSubgroupKer
import Definitions.hex_98.hex_bb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterDeRham_3b9264f2cb74b969
import Definitions.hex_20.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_DeRhamJacobian_IsdRJ
import Definitions.hex_02.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsOpenUnitSubgroupKerStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_open_subgroup_heckeChar_eq_one : ∀ {E : Type} [Field E] [NumberField E] (χ : HChar E) (w : HeightOneSpectrum (𝓞 E)),
    ∃ U : Subgroup (w.adicCompletion E)ˣ, IsOpen (U : Set (w.adicCompletion E)ˣ) ∧ (∀ x ∈ U, IsUnitAt w x) ∧
      ∀ x ∈ U, χ.1 (localIdele E w x) = 1 := by sorry
