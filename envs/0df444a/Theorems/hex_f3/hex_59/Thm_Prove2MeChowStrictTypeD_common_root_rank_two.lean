-- Prove2me | Theorems.hex_f3.hex_59.Thm_Prove2MeChowStrictTypeD_common_root_rank_two
-- name    : Prove2MeChowStrictTypeD.common_root_rank_two
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T07:48:31.96788+00:00
-- url     : https://prove2.me/theorems/f3594560-d658-5f08-9244-c6bdea4a3574
-- title:
--   The rank-two boundary has a common root
-- statement:
--   At rank two the polynomial equals (X+1)², and the rank-three polynomial also vanishes at −1. [Original source](https://doi.org/10.1016/j.jmaa.2022.126019) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/chow-conjecture/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/chow-conjecture/NOVELTY.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/chow-conjecture/README.md)
-- source:
--   Chow, §§2 and 5, strict strengthening of the consecutive interlacing question, https://doi.org/10.1016/j.jmaa.2022.126019

import Definitions.hex_c0.hex_c7.Def_Prove2MeChowStrictTypeD

open Prove2MeChowStrictTypeD

open scoped BigOperators

theorem Prove2MeChowStrictTypeD.common_root_rank_two :
    eulerian 2=(Polynomial.X+1)^2 ∧ (eulerian 3).IsRoot (-1) := by sorry
