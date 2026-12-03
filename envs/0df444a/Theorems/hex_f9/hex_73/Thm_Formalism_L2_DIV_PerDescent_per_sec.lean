-- Prove2me | Theorems.hex_f9.hex_73.Thm_Formalism_L2_DIV_PerDescent_per_sec
-- name    : Formalism.L2.DIV.PerDescent.per_sec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T05:32:12.714506+00:00
-- url     : https://prove2.me/theorems/f973dd78-93fc-567e-8b77-c24c2d3efbad
-- title:
--   Per Descent: per sec
-- statement:
--   The Per Descent construction uses the per sec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisibilityRemainder/RationalColumns/Descent.lean#L29-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisibilityRemainder/RationalColumns/Descent.lean#L29-L63

import Definitions.hex_6a.hex_f2.Def_Formalism_LocalRingCardinality_DataBu
import Definitions.hex_9b.hex_2b.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityRemainder_RationalColumns_Descent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.PerDescent
open Formalism.BasicNotions

theorem Formalism.L2.DIV.PerDescent.per_sec (D : D7) (u : D.what₂.Word) (φ : D.what₂.Mu u) {n d : ℕ} (μ : D.what₂.Tup) (hμ : μ = D.what₂.mu0)
    (a : (Fin n → D.what₂.LL) → D.what₂.Amb μ)
    (e : (Fin d → D.what₂.LL) ≃ₗ[D.what₂.LL] D.div.RR.V) (p : (Fin n → D.what₂.LL) → (Fin d → D.what₂.LL))
    (β : (Fin d → D.what₂.LL) →ₗ[D.what₂.LL] D.what₂.LL)
    (hp : Function.Surjective p)
    (hV : D.what₂.V0 μ = Submodule.span ℂ (Set.range a))
    (hι : ∀ F, D.what₂.iota μ (a F) = D.jEE (e (p F)))
    (hper : ∀ F, D.what₂.perCol u μ φ (a F) = D.what₂.embLL (β (p F))) (y : Fin d → D.what₂.LL) :
    D.what₂.perCol u D.what₂.mu0 φ (D.what₂.sec D.what₂.mu0 (D.jEE (e y))) = D.what₂.embLL (β y) := by sorry
