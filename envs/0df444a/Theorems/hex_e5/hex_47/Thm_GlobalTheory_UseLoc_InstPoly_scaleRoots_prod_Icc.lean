-- Prove2me | Theorems.hex_e5.hex_47.Thm_GlobalTheory_UseLoc_InstPoly_scaleRoots_prod_Icc
-- name    : GlobalTheory.UseLoc.InstPoly.scaleRoots_prod_Icc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:23:31.624616+00:00
-- url     : https://prove2.me/theorems/e547ac6a-574b-55d9-a034-bd1dcfe0e30c
-- title:
--   Inst Poly: scale Roots prod Icc
-- statement:
--   The Inst Poly construction uses the scale Roots prod Icc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ScaleRootsProdIcc.lean#L25-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ScaleRootsProdIcc.lean#L25-L31

import Mathlib
import Definitions.hex_ab.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftQMk
import Definitions.hex_af.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ScaleRootsProdIcc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pass GlobalTheory.Cut GlobalTheory.UseLoc Module Classical
noncomputable section
open GlobalTheory GlobalTheory.UseLoc GlobalTheory.UseLoc.InstPoly
open Polynomial

theorem GlobalTheory.UseLoc.InstPoly.scaleRoots_prod_Icc {R : Type} [CommRing R] [IsDomain R] (a : ℕ → R) (s : R) (S : Finset ℕ) :
    (∏ c ∈ S, (X - C (a c))).scaleRoots s = ∏ c ∈ S, (X - C (s * a c)) := by sorry
