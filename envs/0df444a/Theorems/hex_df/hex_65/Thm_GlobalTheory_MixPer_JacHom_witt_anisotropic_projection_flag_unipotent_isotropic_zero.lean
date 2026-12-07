-- Prove2me | Theorems.hex_df.hex_65.Thm_GlobalTheory_MixPer_JacHom_witt_anisotropic_projection_flag_unipotent_isotropic_zero
-- name    : GlobalTheory.MixPer.JacHom.witt_anisotropic_projection_flag_unipotent_isotropic_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T20:49:42.370371+00:00
-- url     : https://prove2.me/theorems/df6527b6-8549-575f-9b4d-2c7524877da2
-- title:
--   Jac Hom: witt anisotropic projection flag unipotent isotropic zero
-- statement:
--   The Jac Hom construction uses the witt anisotropic projection flag unipotent isotropic zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/JacobiActionTargetFlagUnipotentHomEquivariant.lean#L114-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/JacobiActionTargetFlagUnipotentHomEquivariant.lean#L114-L117

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_71.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacobiActionTargetFlagUnipotentHomEquivariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.MixModel GlobalTheory.MixPer
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.MixPer GlobalTheory.MixPer.JacHom
variable {D : D7}
variable (ψ : AddChar (AF D.host.F) ℂ) {T T₀ : HSp D} {ρ : ℕ} (d : HypDec T T₀ ρ) (S : HSp D) (y : Mx D S.rank ρ)

theorem GlobalTheory.MixPer.JacHom.witt_anisotropic_projection_flag_unipotent_isotropic_zero {g : GA D T} (hg : g ∈ flagN d) (ξ : Mx D ρ S.rank) : d.p0 ⬝ (mt T g ⬝ d.incX S ξ) = 0 := by sorry
