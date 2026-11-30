-- Prove2me | Theorems.hex_f9.hex_34.Thm_Constructible_ContinuumFormula_injects_textbookEUniformWitnessStage_lCarrier
-- name    : Constructible.ContinuumFormula.injects_textbookEUniformWitnessStage_lCarrier
-- status  : Proved
-- author  : @Victorized
-- created : 2026-10-26T00:06:19.011591+00:00
-- url     : https://prove2.me/theorems/f9344b03-cc7b-43a6-a5ed-a32ee13cb81c
-- title:
--   Every finite uniform-witness stage has internal size at most kappa
-- statement:
--   Let $S,U,\kappa\in L$, where $\kappa$ is an internal cardinal with $\omega\subseteq\kappa$ and $S$ has an internal injection into $\kappa$. For every natural number $n$, the textbook E uniform-witness stage $S_n(S,U)$ admits an internal injection
--
--   $$
--   S_n(S,U)\hookrightarrow\kappa.
--   $$
--
--   The parameter $U$ is the constructible set used by the specified witness operation. This bounds every finite stage of witness closure.
--
--   The original constructible-universe formalization is by **Zike Liu**, copyright 2026, Apache-2.0; see the [pinned source](https://github.com/05-02-07/lean-constructible-universe/tree/7f5a7d03d63d9769172f17350bbe8303996e5b53). This Prove2Me adaptation preserves the original copyright notices.
--
--   **Formalization credit:** **Wentao Li (Victor)**, under the Prove2Me account **Victorized**, with assistance from OpenAI Codex.
-- source:
--   Zike Liu, constructible-universe formalization, Apache-2.0, commit 7f5a7d03d63d9769172f17350bbe8303996e5b53, theorem Constructible.ContinuumFormula.injects_textbookEUniformWitnessStage_lCarrier; https://github.com/05-02-07/lean-constructible-universe/blob/7f5a7d03d63d9769172f17350bbe8303996e5b53/ConstructibleUniverse/SetTheory/ZFC/Constructible/TextbookEUniformWitnessCardinality.lean#L119.

import Definitions.hex_29.hex_d4.Def_CH_ConstructibleGCH_HullIteration
set_option maxHeartbeats 2000000

universe u

theorem Constructible.ContinuumFormula.injects_textbookEUniformWitnessStage_lCarrier : ∀ {seed U kappa : Constructible.Model.LCarrier.{u}},
  @Constructible.ContinuumFormula.IsCardinal.{u + 1} Constructible.Model.LCarrier.{u}
      Constructible.Model.lCarrierMem.{u} kappa →
    @Constructible.ContinuumFormula.IsSubsetOf.{u + 1} Constructible.Model.LCarrier.{u}
        Constructible.Model.lCarrierMem.{u} Constructible.Model.omegaLCarrier.{u} kappa →
      @Constructible.ContinuumFormula.Injects.{u + 1} Constructible.Model.LCarrier.{u}
          Constructible.Model.lCarrierMem.{u} seed kappa →
        ∀ (n : Nat),
          @Constructible.ContinuumFormula.Injects.{u + 1} Constructible.Model.LCarrier.{u}
            Constructible.Model.lCarrierMem.{u} (Constructible.Model.textbookEUniformWitnessStage.{u} seed U n) kappa := by sorry
