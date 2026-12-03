-- Prove2me | Theorems.hex_db.hex_a9.Thm_Formalism_MainNotions_N_K_selRho_le_sN
-- name    : Formalism.MainNotions.N.K.selRho_le_sN
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T18:38:01.765222+00:00
-- url     : https://prove2.me/theorems/dba9ed32-b3c3-5acc-ade8-7cebebdaeb6d
-- title:
--   K: sel Rho le s N
-- statement:
--   The K construction uses the sel Rho le s N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/HigherColumnInvariantsBound.lean#L198-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/HigherColumnInvariantsBound.lean#L198-L204

import Definitions.hex_90.hex_e4.Def_Formalism_AdmissibleDesigns_NonemptyPl
import Definitions.hex_5c.hex_d5.Def_Formalism_AdmissibleDesigns_HigherColumnInvariantsBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Formalism.BasicNotions Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Formalism.MainNotions Formalism.MainNotions.N
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology
variable {D : D7} (i : D.nd.Loc) (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
  {A T' G : Type} [Ring A] [Algebra (D.nd.O i) A] [CommRing T'] [Algebra T' A] [Group G] [TopologicalSpace G]

theorem Formalism.MainNotions.N.K.selRho_le_sN (M : Type) [AddCommGroup M] [Module A M] [Module (D.nd.O i) M]
    [SMulCommClass A (D.nd.O i) M]
    (r : G →* A) (χ : G →* T'ˣ) {ι : Type} [Fintype ι] [DecidableEq ι]
    (colIdx : ι → ℕ) (Dw : ℕ → Subgroup G) (what₂ : Finset ℕ)
    (F : ∀ w, Submodule (D.nd.O i) (H1z (resRep (uRep (D.nd.O i) (M := M) r χ) (Dw w))))
    {Vo : Type} (Io : Vo → Subgroup G) (h : TieSel1 i ρ π M r χ colIdx Dw what₂ F Io) :
    Module.length (D.nd.O i) ↥(selRho M r χ colIdx Dw what₂ F Io) ≤ sN i ρ π := by sorry
