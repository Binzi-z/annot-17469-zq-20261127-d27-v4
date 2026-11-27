# 认证校验的抽象运行步数审计

题面见 task/PROMPT.txt。仓库附本地合成输入及其格式检查。

## 离线审计器（audit/，纯 Go 标准库）

对两个完全虚构的认证校验流程做离线审计：只解释合成指令、传播公开/敏感标签、
计数公开步骤，不访问任何真实认证函数。

- **输入模型**（`audit/model.go`）：合成指令集 `CONST/PUBLIC/SECRET/MIX/DELAY/BRANCH/LOOP/RET`；
  循环必须有界（立即数或寄存器上界 + 声明的公开最大上界 `MaxBound`）；公开分组为
  `PubLens`（公开输入长度）；`DELAY` 为允许延迟的声明开销操作；返回码 0=成功 1=失败 2=拒绝。
- **解释器**（`audit/interp.go`）：执行合成指令、传播标签、记录每条指令的公开步骤轨迹；
  运行时检查循环上界证明义务（敏感上界缺声明最大值、或实际次数超过声明最大值 → 义务失败）。
- **分析器**（`audit/analyze.go`）：抽象解释做污点剪枝（只枚举能到达控制决策的敏感标志），
  在每个公开分组内把等长状态逐项配对（成功/失败/拒绝路径两两比较公开步骤序列），
  输出最早步骤分歧的抽象指令编号与两份可逐步复验的合成证据（`VerifyEvidence` 重放校验）；
  无法证明公开步骤上界时明确暂缓（DEFER）。
- **独立参考**（`audit/reference.go`）：不做静态推理，对短程序枚举全部公开分组 ×
  全部敏感标志赋值，仅依据运行时循环观测判定暂缓；测试覆盖合并分支、条件提前返回、空循环，
  并在 400 个生成程序上与分析器逐一核对判定与分歧步骤一致。
- **增量复验**（`audit/incremental.go` + `audit/gen.go`）：固定种子（17469）生成 1000 个
  合成子程序与 300 个引用它们的上下文；改动一个循环上界只重新核验引用它的上下文，
  并与全量重算交叉核对。

## 使用

```powershell
go test ./...                  # 全部测试（含 fixture 格式检查）
go run ./audit demo            # 审计两个虚构流程 + 一个不可判上界的流程，写出证据 JSON
go run ./audit verify naive-compare naive-compare_evidence_runA.json naive-compare_evidence_runB.json
go run ./audit scale           # 千级子程序 + 增量复验演示
```
