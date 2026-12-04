-- Prove2me | Theorems.hex_e3.hex_22.Thm_GlobalTheory_BigNZ_I_eq_l
-- name    : GlobalTheory.BigNZ.I_eq_l
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T14:04:17.852645+00:00
-- url     : https://prove2.me/theorems/e32255f0-c59f-5a10-b51d-f7b420de9fb9
-- title:
--   Big NZ: I eq l
-- statement:
--   The Big NZ construction uses the I eq l property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsINeZeroKind.lean#L133-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsINeZeroKind.lean#L133-L135

import Mathlib
import Definitions.hex_69.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLagrModelOfIsLin
import Definitions.hex_52.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCompactSupportFinprodSchwartzBruhatFiniteAdel
import Definitions.hex_b4.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantFinprodSchwartzBruhatFiniteAdel
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_5e.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsINeZeroKind
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BigNZ
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField MeasureTheory Filter Topology
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped TensorProduct Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {a a' : ℕ} {B : Base F E} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}
  {R : RealMaps F a a'} {Rf : FinMaps F a a'}

theorem GlobalTheory.BigNZ.I_eq_l (hT : IsTriple B G X om om') {l : ((Fin a × Fin (a + a') → AF F) → ℂ) →ₗ[ℂ] ℂ}
    (hl : ∀ Φ ∈ schA F _, l Φ = G.M.I om Φ 1) {Φ} (hΦ : Φ ∈ schA F _) (x : UA σ G.W.J) : G.M.I om Φ x = l (om (1, x) Φ) := by sorry
