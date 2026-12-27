import Lake
open Lake DSL

package ftdlean where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "28937b8d861110361b10e1743d8059f5ce64e728"

@[default_target]
lean_lib FTD where
