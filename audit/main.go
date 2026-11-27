package main

import (
	"fmt"
	"os"
)

func main() {
	cmd := "demo"
	if len(os.Args) > 1 {
		cmd = os.Args[1]
	}
	switch cmd {
	case "demo":
		runDemo()
	case "scale":
		runScale()
	case "verify":
		if len(os.Args) < 5 {
			fmt.Println("usage: synthaudit verify <flow-name> <evidenceA.json> <evidenceB.json>")
			os.Exit(2)
		}
		runVerify(os.Args[2], os.Args[3], os.Args[4])
	default:
		fmt.Println("usage: synthaudit [demo | scale | verify <flow> <evA.json> <evB.json>]")
		os.Exit(2)
	}
}
