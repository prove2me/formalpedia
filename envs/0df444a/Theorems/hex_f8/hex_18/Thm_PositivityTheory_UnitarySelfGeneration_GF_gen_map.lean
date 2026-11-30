-- Prove2me | Theorems.hex_f8.hex_18.Thm_PositivityTheory_UnitarySelfGeneration_GF_gen_map
-- name    : PositivityTheory.UnitarySelfGeneration.GF.gen_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:41:31.962942+00:00
-- url     : https://prove2.me/theorems/f8181c6c-e782-4137-8fc2-0e91e895cec1
-- title:
--   GF: gen map
-- statement:
--   The GF construction uses the gen map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/LGenflagFld.lean#L16-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/LGenflagFld.lean#L16-L24

import Definitions.hex_b7.hex_e9.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_LGenflagLU
import Definitions.hex_03.hex_eb.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_LGenflagFld
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar Matrix
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.GF
variable {S : Type} {r : S → ℕ} {Ω : Type} [Field Ω]

theorem PositivityTheory.UnitarySelfGeneration.GF.gen_map {F : Type} [Field F] [Algebra Ω F] (u : ∀ σ, Matrix (Fin (r σ)) (Fin (r σ)) F)
    (hu : ∀ σ, Uni (u σ)) (σ : S) :
    (gen Ω r σ).map (MvPolynomial.aeval (R := Ω) (ent u)).toRingHom = u σ := by sorry
