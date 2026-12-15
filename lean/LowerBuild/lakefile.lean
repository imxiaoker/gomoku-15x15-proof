import Lake
open Lake DSL

package «lower-bound» where
  srcDir := ".."
  precompileModules := (get_config? precompile) != some "false"

require «gomoku-lean» from ".."

lean_lib LowerCore where
  roots := #[`LowerCore, `Lower19, `LowerAudit, `Bounds19]
  globs := #[.submodules `LowerCore, .submodules `Lower19,
    .one `LowerAudit.ReverseReq, .one `LowerAudit.ReverseRecords]

lean_exe check19 where
  root := `LowerAudit.Main

lean_exe review19 where
  root := `LowerAudit.Review
