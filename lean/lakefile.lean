import Lake
open Lake DSL

package «gomoku-lean» where
  version := v!"0.1.0"
  precompileModules := (get_config? precompile) != some "false"

@[default_target]
lean_lib Gomoku

@[default_target]
lean_lib Pilot

-- 实验只由本目标导入，不参与数学证明。
lean_lib Bench

-- 单类分别构建，所有外部输入就绪后才构建 Upper。
lean_lib Classes

lean_lib Upper

-- 仅供测量窗口扫描速度和局面表内存。
lean_lib PackedScan

lean_exe scanRate where
  root := `ScanRate

lean_exe readGKPC where
  root := `ReadGKPC

lean_exe layerRate where
  root := `LayerRate

lean_exe checkGKPC where
  root := `CheckGKPC
