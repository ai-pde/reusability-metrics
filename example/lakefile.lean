import Lake
open Lake DSL

package «example»

@[default_target]
lean_lib «MyLib» where

@[default_target]
lean_lib «Problems» where
  globs := #[.submodules `Problems]
