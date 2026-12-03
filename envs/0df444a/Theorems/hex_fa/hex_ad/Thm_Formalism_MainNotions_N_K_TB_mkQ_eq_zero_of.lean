-- Prove2me | Theorems.hex_fa.hex_ad.Thm_Formalism_MainNotions_N_K_TB_mkQ_eq_zero_of
-- name    : Formalism.MainNotions.N.K.TB.mkQ_eq_zero_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T18:43:34.53141+00:00
-- url     : https://prove2.me/theorems/faaddcfb-bdfb-5499-b7bd-5d2a80bc3d66
-- title:
--   TB: mk Q eq zero of
-- statement:
--   The TB construction uses the mk Q eq zero of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/MemUnramifiedOfCoboundary.lean#L93-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/MemUnramifiedOfCoboundary.lean#L93-L95

import Definitions.hex_a9.hex_e4.Def_Formalism_AdmissibleDesigns_TrCMemZ1D
import Definitions.hex_2d.hex_db.Def_Formalism_AdmissibleDesigns_MemUnramifiedOfCoboundary
import Theorems.hex_1a.hex_60.Thm_Formalism_RepresentationBoundsCohomology_BR_mkQ_eq_zero_of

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
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.TB
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Formalism.WeaklyAdmissibleFiltrations Formalism.NG Formalism.RepresentationBoundsCohomology.BR
variable {O Γ M : Type} [CommRing O] [Group Γ] [AddCommGroup M] [Module O M] (ρ : Representation O Γ M)

theorem Formalism.MainNotions.N.K.TB.mkQ_eq_zero_of (z : coZ1s ρ) (h : (z : Γ → M) ∈ coB1 ρ) :
    (Submodule.mkQ _ z : H1z ρ) = 0 := by sorry
