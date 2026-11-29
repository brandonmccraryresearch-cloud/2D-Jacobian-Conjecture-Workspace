#!/bin/bash
# W32-P43 launch.sh <script> [args...]: run a W32-P43 script detached as hatch (call as root)
Z=/home/hatch/workspace/theorem-r-campaign/W32-P43
case "$1" in code/*.sh) ;; *) echo refuse; exit 2;; esac
su - hatch -c "(setsid nohup bash $Z/$* > /dev/null 2>&1 &)"
