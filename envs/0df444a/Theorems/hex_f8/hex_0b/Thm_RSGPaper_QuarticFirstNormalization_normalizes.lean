-- Prove2me | Theorems.hex_f8.hex_0b.Thm_RSGPaper_QuarticFirstNormalization_normalizes
-- name    : RSGPaper.QuarticFirstNormalization.normalizes
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T17:45:02.391119+00:00
-- url     : https://prove2.me/theorems/f80bea50-ec1f-5b5b-8191-507a425d4815
-- title:
--   Normal form of the first quadratic profile
-- statement:
--   For positive dimension, a profile that vanishes at zero and satisfies the stated constraints can be centered by a linear correction to give the canonical first profile.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, Hexagon v2 preprint, https://hexagonmath.org/2611.01261v2, Theorem 5.2 and Appendix A.5

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07

set_option autoImplicit false

theorem RSGPaper.QuarticFirstNormalization.normalizes :
∀ {m : ℕ} (M : RSGPaper.BooleanMonomials.Cube m →ₗ[RSGPaper.BooleanMonomials.Bit] RSGPaper.BooleanMonomials.Cube m)
  (f : RSGPaper.QuarticDirectionSpan.Position m → RSGPaper.QuarticDirectionSpan.Position m),
  f 0 = 0 →
    RSGPaper.QuarticFirstNormalization.Constraints M f →
      0 < m →
        ∃ (c : RSGPaper.QuarticDirectionSpan.Position m),
          ∀ (x : RSGPaper.QuarticDirectionSpan.Position m),
            RSGPaper.QuarticNormalizeProfile.centered f c x = RSGPaper.QuarticFirstPolar.profile M x := by sorry
