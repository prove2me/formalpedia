-- Prove2me | Theorems.hex_eb.hex_20.Thm_WeakTree3_Native_after_cherry_upper_cert
-- name    : WeakTree3.Native.after_cherry_upper_cert
-- status  : Open
-- author  : @loader3229
-- created : 2026-12-13T08:45:49.250231+00:00
-- url     : https://prove2.me/theorems/eb20baa0-7f25-5557-aa40-8849ef060164
-- title:
--   Native cherry-opening certificate
-- statement:
--   Open certificate for the star-then-cherry opening branch of the weak tree(3) upper bound.
-- source:
--   https://arxiv.org/abs/2601.19658 ; Dstty/weak-tree3 Lean repository ; Zhiqiu Cao, Zhihu (2026-12-04)

import Std
import Definitions.hex_23.hex_7d.Def_WeakTree3_definitions
import Definitions.hex_86.hex_86.Def_WeakTree3_branches
import Definitions.hex_b0.hex_1f.Def_WeakTree3_native

namespace WeakTree3.Native
theorem after_cherry_upper_cert (xs : List RootedTree)
    (hbad : (starTree :: forkTree 1 1 0 :: xs).Pairwise (fun s t => ¬ Embeds s t))
    (hfit : RowCharging.Fits (fun t : RootedTree => t.vertices.length) 6 xs) :
    6 + xs.length ≤ 37984690765824 := by sorry
end WeakTree3.Native
